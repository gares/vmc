(** * L3: universe instances and the handler of SUBSTINSTANCE

    An instance [UVars.Instance.t = Quality.t array * Level.t array]
    (uVars.ml:98) is a pointer to a block of tag 0 with two fields, the
    quality array and the level array; an empty array is [Atom(0)] (or a
    block of tag 0 without fields, which [Refine/Repr.v] also relates to an
    empty L2 block). There are no qualities: the quality array is empty. A
    level [Level.t = { hash; data }] (univ.ml:133-135) is a pointer to a
    block with two fields; its [data] is an immediate ([Set]), a block of
    tag 0 ([Level g]) or a block of tag 1 holding [Val_int n] ([Var n]).

    SUBSTINSTANCE n (rocq_interp.c:1404-1412) calls the OCaml function
    [UVars.subst_instance_instance accu gd[n]] (uVars.ml:246-250) through
    [rocq_subst_instance] ([caml_callback2_exn], rocq_interp.c:275-283).
    [handler_u] is the effect of the callback without the collections it
    may run: those are steps [gc_step_full] before it, with the same roots
    ([accu], [rocq_env], pushed by [Setup_for_caml_call], the stack, and
    [rocq_global_data]). The result is [gd[n]] itself when no level
    changes ([Array.Smart.map] returns its argument when every element is
    physically the same, [hu_same]); otherwise a fresh pair holding the
    quality array of [gd[n]] and a fresh level array ([hu_fresh]). An index
    out of range raises [Invalid_argument]: the VM does not return, and
    [handler_u] has no step there. *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model.
Local Open Scope Z_scope.

(** The fields of an OCaml array (of tag 0). *)
Definition warray (h : gmap blk block) (w : word) : option (list word) :=
  match w with
  | WAtom t => if bool_decide (t = 0) then Some [] else None
  | WPtr b =>
      match h !! b with
      | Some (Block t ws) => if bool_decide (t = 0) then Some ws else None
      | None => None
      end
  | _ => None
  end.

(** The quality array and the levels of an instance without qualities. *)
Definition inst_words (h : gmap blk block) (w : word) : option (word * list word) :=
  match w with
  | WPtr b =>
      match h !! b with
      | Some (Block t [q; l]) =>
          if bool_decide (t = 0) then
            match warray h q, warray h l with
            | Some [], Some ls => Some (q, ls)
            | _, _ => None
            end
          else None
      | _ => None
      end
  | _ => None
  end.

(** [Level.var_index] read on the [data] field of a level: [Some (Some n)]
    for [Var n], [Some None] for another level, [None] where the field is
    not a [RawLevel.t]. *)
Definition wlevel_index (h : gmap blk block) (w : word) : option (option Z) :=
  match w with
  | WPtr b =>
      match h !! b with
      | Some (Block _ [_; d]) =>
          match d with
          | WInt _ => Some None
          | WAtom t => if bool_decide (t = 1) then None else Some None
          | WPtr bd =>
              match h !! bd with
              | Some (Block t fs) =>
                  if bool_decide (t = 1) then
                    match fs with [WInt n] => Some (Some n) | _ => None end
                  else Some None
              | None => None
              end
          | _ => None
          end
      | _ => None
      end
  | _ => None
  end.

(** [UVars.subst_instance_level] (uVars.ml:228-231) by the levels [li]. *)
Definition wsubst_level (h : gmap blk block) (li : list word) (l : word) : option word :=
  match wlevel_index h l with
  | Some (Some n) => if bool_decide (0 ≤ n) then li !! Z.to_nat n else None
  | Some None => Some l
  | None => None
  end.

Fixpoint wsubst_levels (h : gmap blk block) (li lu : list word) : option (list word) :=
  match lu with
  | [] => Some []
  | l :: lu =>
      match wsubst_level h li l, wsubst_levels h li lu with
      | Some l', Some lr => Some (l' :: lr)
      | _, _ => None
      end
  end.

Inductive handler_u (prog : list Z) (gdp : iroots) : opcode → state → state → Prop :=
| hu_same pc stk accu env x h n bg gbl wu qi li qu lu :
    operand prog pc = Some n → 0 ≤ n →
    ir_gdata gdp = WPtr bg → h !! bg = Some gbl → ordinary_block gbl → gbl.(blk_fields) !! Z.to_nat n = Some wu →
    inst_words h accu = Some (qi, li) → inst_words h wu = Some (qu, lu) →
    wsubst_levels h li lu = Some lu →
    handler_u prog gdp SUBSTINSTANCE (St pc stk accu env x h) (St (pc + 1) stk wu env x h)
| hu_fresh pc stk accu env x h n bg gbl wu qi li qu lu lr bp bl :
    operand prog pc = Some n → 0 ≤ n →
    ir_gdata gdp = WPtr bg → h !! bg = Some gbl → ordinary_block gbl → gbl.(blk_fields) !! Z.to_nat n = Some wu →
    inst_words h accu = Some (qi, li) → inst_words h wu = Some (qu, lu) →
    wsubst_levels h li lu = Some lr → lr ≠ lu →
    h !! bp = None → h !! bl = None → bp ≠ bl →
    handler_u prog gdp SUBSTINSTANCE (St pc stk accu env x h)
      (St (pc + 1) stk (WPtr bp) env x (<[bp := Block 0 [qu; WPtr bl]]> (<[bl := Block 0 lr]> h))).

Lemma handler_u_op prog gdp op σ σ' : handler_u prog gdp op σ σ' → op = SUBSTINSTANCE.
Proof. by case. Qed.

(** The step changes [pc], [accu] and the heap only. *)
Lemma handler_u_regs prog gdp op σ σ' :
  handler_u prog gdp op σ σ' →
  σ'.(st_pc) = σ.(st_pc) + 1 ∧ σ'.(st_stack) = σ.(st_stack) ∧ σ'.(st_env) = σ.(st_env) ∧
  σ'.(st_extra) = σ.(st_extra).
Proof. by case. Qed.

(** The step only adds blocks. *)
Lemma handler_u_heap_sub prog gdp op σ σ' :
  handler_u prog gdp op σ σ' → σ.(st_heap) ⊆ σ'.(st_heap).
Proof.
  case=> //= *. etrans; [|apply: insert_subseteq]; first by apply: insert_subseteq.
  by rw lookup_insert_ne.
Qed.

(** The premises of a step of [handler_u], as the C handler reads them. *)
Lemma handler_u_pre prog gdp op pc stk a e x h σ' :
  handler_u prog gdp op (St pc stk a e x h) σ' →
  ∃ n bg gbl wu, operand prog pc = Some n ∧ 0 ≤ n ∧ ir_gdata gdp = WPtr bg ∧ h !! bg = Some gbl ∧ ordinary_block gbl ∧
    gbl.(blk_fields) !! Z.to_nat n = Some wu ∧
    ∃ qi li qu lu lr, inst_words h a = Some (qi, li) ∧ inst_words h wu = Some (qu, lu) ∧
      wsubst_levels h li lu = Some lr.
Proof.
  move=> H. inversion H; subst; eexists _, _, _, _; (split_and!; try eassumption);
    eexists _, _, _, _, _; split_and!; eassumption.
Qed.

(** What [rocq_subst_instance] returns (the trusted specification of
    c/src/vm_state.h): the levels are read in the heap [h] of the call, the
    result lies in the heap [h1] left by the collections the callback may
    run; [h2] is [h1] with the blocks of the result. *)
Definition subst_result (h h1 : gmap blk block) (a wu w : word) (h2 : gmap blk block) : Prop :=
  ∃ qi li qu lu lr, inst_words h a = Some (qi, li) ∧ inst_words h wu = Some (qu, lu) ∧
    wsubst_levels h li lu = Some lr ∧
    ((lr = lu ∧ w = wu ∧ h2 = h1) ∨
     (lr ≠ lu ∧ ∃ bp bl, w = WPtr bp ∧ h1 !! bp = None ∧ h1 !! bl = None ∧ bp ≠ bl ∧
        h2 = <[bp := Block 0 [qu; WPtr bl]]> (<[bl := Block 0 lr]> h1))).

(** ** The readers survive a collection

    [R] is the set of blocks kept by a collection from [h] to [h1]: closed
    under the fields in [h], and the same in [h1]. *)
Definition kept_in (R : gset blk) (w : word) : Prop := ∀ b, word_blk w = Some b → b ∈ R.

Lemma collect_kept ws h h1 :
  collect ws h h1 →
  ∃ R, (∀ w, w ∈ ws → kept_in R w) ∧ heap_closed h R ∧ ∀ b, b ∈ R → h1 !! b = h !! b.
Proof.
  move=> [R [HR [Hc ->]]]. exists R. split_and!.
  - move=> w Hw b Hb. exact: HR Hw Hb.
  - done.
  - move=> b Hb. case E: (h !! b) => [bl|].
    + by apply map_lookup_filter_Some.
    + apply map_lookup_filter_None. by left.
Qed.

Lemma kept_field R h b t ws w :
  heap_closed h R → b ∈ R → h !! b = Some (Block t ws) → w ∈ ws → kept_in R w.
Proof. move=> Hc Hb Hh Hw b' Hb'. exact: Hc Hb Hh Hw Hb'. Qed.

Section Kept.
Context (R : gset blk) (h h1 : gmap blk block).
Context (Hc : heap_closed h R) (Hk : ∀ b, b ∈ R → h1 !! b = h !! b).

Lemma warray_kept w ws :
  kept_in R w → warray h w = Some ws → warray h1 w = Some ws ∧ ∀ w', w' ∈ ws → kept_in R w'.
Proof.
  case: w => //=.
  - move=> b Hw. have Hb := Hw b eq_refl. rw (Hk b Hb).
    case E: (h !! b) => [[t fs]|] //. case: bool_decide => // -[<-]. split=> // w'.
    exact: kept_field Hc Hb E.
  - move=> t _. case: bool_decide => // -[<-]. split=> // w' /elem_of_nil [].
Qed.

Lemma inst_words_kept w q ls :
  kept_in R w → inst_words h w = Some (q, ls) →
  inst_words h1 w = Some (q, ls) ∧ ∀ l, l ∈ ls → kept_in R l.
Proof.
  case: w => //= b Hw. have Hb := Hw b eq_refl. rw (Hk b Hb).
  case E: (h !! b) => [[t fs]|] //.
  case: fs E => [|q' [|l' [|]]] // E. case: bool_decide => //.
  have Hq := kept_field _ _ _ _ _ q' Hc Hb E ltac:(set_solver).
  have Hl := kept_field _ _ _ _ _ l' Hc Hb E ltac:(set_solver).
  case Eq: (warray h q') => [[|]|] //. case El: (warray h l') => [ls'|] // [<- <-].
  have [-> _] := warray_kept _ _ Hq Eq. have [-> ?] := warray_kept _ _ Hl El. done.
Qed.

Lemma wlevel_index_kept l : kept_in R l → wlevel_index h1 l = wlevel_index h l.
Proof.
  case: l => //= b Hw. have Hb := Hw b eq_refl. rw (Hk b Hb).
  case E: (h !! b) => [[t fs]|] //.
  case: fs E => [|x [|d [|]]] // E. case: d E => // bd E.
  have Hd := kept_field _ _ _ _ _ (WPtr bd) Hc Hb E ltac:(set_solver).
  by rw (Hk bd (Hd bd eq_refl)).
Qed.

Lemma wsubst_levels_kept li lu :
  (∀ l, l ∈ lu → kept_in R l) → wsubst_levels h1 li lu = wsubst_levels h li lu.
Proof.
  elim: lu => //= l lu IH Hl. rw /wsubst_level wlevel_index_kept; first by apply: Hl; set_solver.
  rw IH // => l' ?. apply: Hl. set_solver.
Qed.
End Kept.

(** The C handler: a collection (with the roots of [gc_step_full]), then
    the step of [handler_u]. The words read are those of blocks reachable
    from the roots, which the collection keeps. *)
Lemma subst_result_step prog gdp pc stk a e x h h1 w h2 n bg gbl wu :
  operand prog pc = Some n → 0 ≤ n → ir_gdata gdp = WPtr bg → h !! bg = Some gbl → ordinary_block gbl →
  gbl.(blk_fields) !! Z.to_nat n = Some wu →
  collect (a :: e :: stk ++ ir_list gdp) h h1 → subst_result h h1 a wu w h2 →
  handler_u prog gdp SUBSTINSTANCE (St pc stk a e x h1) (St (pc + 1) stk w e x h2).
Proof.
  move=> Hn Hn0 Hg Hb Ho Hf Hcol [qi [li [qu [lu [lr [Ha [Hu [Hs Hr]]]]]]]].
  have [R [HR [Hc Hk]]] := collect_kept _ _ _ Hcol.
  have Hgk : kept_in R (WPtr bg).
  { apply: HR. rw -Hg /ir_list. set_solver. }
  have Hb1 : h1 !! bg = Some gbl by rw (Hk bg (Hgk bg eq_refl)).
  have Hwu : kept_in R wu.
  { clear Ho. case: gbl Hb Hf Hb1 => t fs Hb Hf _ /=. apply: (kept_field _ _ _ _ _ _ Hc (Hgk bg eq_refl) Hb).
    exact: list_elem_of_lookup_2 Hf. }
  have [Ha1 _] := inst_words_kept _ _ _ Hc Hk _ _ _ (HR a ltac:(set_solver)) Ha.
  have [Hu1 Hlu] := inst_words_kept _ _ _ Hc Hk _ _ _ Hwu Hu.
  have Hs1 : wsubst_levels h1 li lu = Some lr by rw (wsubst_levels_kept _ _ _ Hc Hk li lu Hlu).
  case: Hr => [[? [-> ->]]|[Hne [bp [bl [-> [Hp [Hl [Hpl ->]]]]]]]].
  - subst lr. exact: hu_same Hn Hn0 Hg Hb1 Ho Hf Ha1 Hu1 Hs1.
  - exact: hu_fresh Hn Hn0 Hg Hb1 Ho Hf Ha1 Hu1 Hs1 Hne Hp Hl Hpl.
Qed.

(** The postcondition of [step_SUBSTINSTANCE] (c/src/vm_ext.h). *)
Lemma handler_u_of_call prog gdp pc stk a e x h h1 w h2 n bg gbl wu :
  0 ≤ pc → prog !! Z.to_nat pc = Some n → 0 ≤ n → ir_gdata gdp = WPtr bg → h !! bg = Some gbl →
  ordinary_block gbl → gbl.(blk_fields) !! Z.to_nat n = Some wu →
  collect (a :: e :: stk ++ ir_list gdp) h h1 → subst_result h h1 a wu w h2 →
  ∃ h1', gc_step_full gdp (St pc stk a e x h) (St pc stk a e x h1') ∧
    handler_u prog gdp SUBSTINSTANCE (St pc stk a e x h1') (St (pc + 1) stk w e x h2).
Proof.
  move=> Hpc Hn Hn0 Hg Hb Ho Hf Hc Hs. exists h1. split; first by split.
  apply: subst_result_step; [exact: operand_lookup|..]; eassumption.
Qed.
