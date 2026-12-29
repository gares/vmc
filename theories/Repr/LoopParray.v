(** * The dispatch loop of the verified interpreter on the machine with
    primitive arrays

    The loop ([rocq_interprete_slice], c/src/vm_loop.c) is verified against
    [ModelParrayStep.vm_safe_pa prog lit], on the runs of [cap_step_pa]
    ([reach_pa]); the ghost table [lit] is a parameter of its specification.

    - An opcode other than the calls, at a state that does not adopt a
      literal, runs as on the machine with primitive integers: the
      hypothesis at that state is [LoopInt63.safe_here_pi]
      ([safe_here_pa_at]), and the tactic [LoopInt63.vm_loop_pre_core]
      gives the preconditions of its handler.
    - MAKEBLOCK1 at a position of [lit] ([adopt_at]): the C handler builds a
      plain block; the postcondition of the dispatch function that runs it
      states the heap after the adoption ([adopt_heap] at [adopt_pos]),
      which the trusted [ModelParray.parray_adopt] gives
      ([subsume_heap_own_adopt]); the step is [hpa_adopt]
      ([reach_adopt_pa]).
    - CHECKCAMLCALL*: the preconditions of the handlers of vm_parray.h
      ([pre_ccall1] ... [pre_ccall3_1], from [safe_ccall_pa]) and their
      step [hpa_call] ([reach_ccall_pa]).
    - The tactics of the dispatch functions: [vm_loop_pre_pa],
      [vm_loop_post_pa]. *)
From refinedc.typing Require Import typing.
From Stdlib Require Import ssreflect Lia.
From stdpp Require Import base list gmap relations.
From VMC.Spec Require Import ArrOps.
From VMC.Machine Require Import Opcodes Capacity.
From VMC.Repr Require Import Model ModelExt ModelExt2 ModelSlice ModelClosure ModelY ModelFix ModelCofix
  Types Rules Loop LoopCofix ModelInst ModelInt63 RulesInt63Spec RulesInt63GSpec LoopInt63
  ModelParray RulesParraySpec ModelParrayStep.
Local Open Scope Z_scope.

(** ** The steps of [handler_pa] *)

Lemma handler_pi_camlcall prog acc gdp op σ σ' :
  handler_pi prog acc gdp op σ σ' → camlcall_kn op = None.
Proof.
  case=> [Hh|[Hh|Hh]].
  - case: Hh => [ [ [H|H] | H] | H]; inversion H; subst;
      repeat match goal with Hm : (_, _) ∈ _ |- _ => mem_inv Hm end; reflexivity.
  - case: (handler_i_int _ _ _ _ _ _ Hh) => -[p Hp]; by destruct op.
  - by rw (handler_u_op _ _ _ _ _ Hh).
Qed.

Lemma handler_pa_pi prog lit acc gdp op σ σ' :
  camlcall_kn op = None → ¬ adopt_at prog lit op σ →
  handler_pa prog lit acc gdp op σ σ' → handler_pi prog acc gdp op σ σ'.
Proof.
  move=> Hk Hna H. case: H Hk Hna => [? ? ? _ H //|pc stk env x h k war d l b Hl Ho ? ? ? ? _ Hna|? k nt ? ? Hk' _ Hk].
  - exfalso. by apply: Hna.
  - by rw Hk in Hk'.
Qed.

Lemma not_adopt_at prog lit op σ : op ≠ MAKEBLOCK1 → ¬ adopt_at prog lit op σ.
Proof. by move=> H [E _]. Qed.

Lemma camlcall_ops_kn op : op ∈ camlcall_ops → is_Some (camlcall_kn op).
Proof. move=> H. rw /camlcall_ops in H. mem_inv H; by eexists. Qed.

Lemma loop_ops_pa_pi op : op ∈ loop_ops_pa → camlcall_kn op = None → op ∈ loop_ops_pi.
Proof.
  move=> /elem_of_app [//|H] Hk. case: (camlcall_ops_kn _ H) => ? E. by rw Hk in E.
Qed.

(** [σ] is reached from [σ0] by the runs of [cap_step_pa], as
    [LoopInt63.reach_pi]. *)
Definition reach_pa (prog lit : list Z) (acc : Z) (gdp : iroots) (cap0 : nat) (σ0 σ : state) (m : nat) : Prop :=
  ∃ c, (c ≤ m)%nat ∧ Z.of_nat c < stack_max ∧ rtc (cap_step_pa prog lit acc gdp) (σ0, cap0) (σ, c).

(** The hypothesis of the loop as an assertion. *)
Section run.
  Context `{!typeG Σ}.
  Definition vm_run_pa (prog lit : list Z) (acc : Z) (gdp : iroots) (cap : nat) (σ0 : state) : iProp Σ :=
    ⌜vm_safe_pa prog lit acc gdp cap σ0⌝.

  Definition FindVmRunPa := {| fic_A := list Z * list Z * Z * iroots * nat * state;
                               fic_Prop '(p, l, a, g, c, s) := vm_run_pa p l a g c s; |}.
  Global Instance related_to_vm_run_pa A (prog lit : A → list Z) acc gdp cap s :
    RelatedTo (λ x : A, vm_run_pa (prog x) (lit x) (acc x) (gdp x) (cap x) (s x)) := {| rt_fic := FindVmRunPa |}.
  Lemma find_in_context_vm_run_pa T :
    find_in_context FindVmRunPa T :- pattern: prog lit acc gdp cap s, vm_run_pa prog lit acc gdp cap s;
      return T (prog, lit, acc, gdp, cap, s).
  Proof.
    iDestruct 1 as (prog lit acc gdp cap s) "[Hb HT]". iExists (prog, lit, acc, gdp, cap, s). iFrame.
  Qed.
  Definition find_in_context_vm_run_pa_inst := [instance find_in_context_vm_run_pa with FICSyntactic].
  Global Existing Instance find_in_context_vm_run_pa_inst | 1.
  Lemma subsume_vm_run_pa A M p1 l1 a1 g1 c1 s1 (p2 l2 : A → list Z) a2 g2 c2 s2 T :
    (∃ x, ⌜p1 = p2 x⌝ ∗ ⌜l1 = l2 x⌝ ∗ ⌜a1 = a2 x⌝ ∗ ⌜g1 = g2 x⌝ ∗ ⌜c1 = c2 x⌝ ∗ ⌜s1 = s2 x⌝ ∗ T x)
    ⊢ subsume (vm_run_pa p1 l1 a1 g1 c1 s1) M (λ x, vm_run_pa (p2 x) (l2 x) (a2 x) (g2 x) (c2 x) (s2 x)) T.
  Proof. iIntros "(% & -> & -> & -> & -> & -> & -> & ?) ? !>". iExists _. iFrame. Qed.
  Definition subsume_vm_run_pa_inst := [instance subsume_vm_run_pa].
  Global Existing Instance subsume_vm_run_pa_inst.
End run.
Global Typeclasses Opaque vm_run_pa.

(** The opcode numbers of [loop_ops_pa]; the largest is CHECKCAMLCALL3_1. *)
Definition loop_numbers_pa : list Z := (λ o, Z.of_nat (opcode_number o)) <$> loop_ops_pa.
Lemma loop_numbers_pa_spec op : op ∈ loop_ops_pa → Z.of_nat (opcode_number op) ∈ loop_numbers_pa.
Proof. move=> H. rw /loop_numbers_pa. exact: (list_elem_of_fmap_2 (λ o, Z.of_nat (opcode_number o))). Qed.

Definition loop_max_pa : Z := 139.
Lemma loop_numbers_pa_range : Forall (λ m, 0 ≤ m ≤ loop_max_pa) loop_numbers_pa.
Proof. apply (bool_decide_unpack _). by vm_compute. Qed.

Lemma not_loop_number_pa n lo hi :
  lo < n ∨ n < 0 → n ≤ hi ∨ loop_max_pa < n →
  n ∉ filter (λ m, lo < m ≤ hi) loop_numbers_pa → n ∉ loop_numbers_pa.
Proof.
  move=> Hlo Hhi Hf Hn. apply: Hf. apply/list_elem_of_filter. split; [|done].
  move: loop_numbers_pa_range => /Forall_forall /(_ n Hn). rw /loop_max_pa in Hhi *. lia.
Qed.

Lemma not_loop_number_pa_big n : loop_max_pa < n → n ∉ loop_numbers_pa.
Proof. move=> Hn Hin. move: loop_numbers_pa_range => /Forall_forall /(_ n Hin). lia. Qed.

(** ** Adoption

    [adopt_pos prog lit pc n]: the opcode [n] at [pc] is a MAKEBLOCK1 0 that
    adopts a literal. [adopted w h]: the heap after the adoption of the
    blocks of the literal at [w] ([hpa_adopt]); [adopt_heap c w h] is it
    when [c], [h] otherwise, and [adopt_pre c w h] the blocks it needs. *)
Definition adopt_pos (prog lit : list Z) (pc n : Z) : bool :=
  bool_decide (n = Z.of_nat (opcode_number MAKEBLOCK1) ∧ pc ∈ lit ∧ operand prog (pc + 1) = Some 0).

Definition adopt_res (b k : blk) (war d : word) (l : list word) (h : gmap blk block) : gmap blk block :=
  <[b := Block parray_tag (d :: l)]> (delete k (match war with WPtr ar => delete ar h | _ => h end)).

Definition adopted (w : word) (h : gmap blk block) : gmap blk block :=
  match w with
  | WPtr b =>
      match h !! b with
      | Some (Block Z0 [WPtr k]) =>
          match h !! k with
          | Some (Block Z0 [war; d]) =>
              match arr_elems h war with Some l => adopt_res b k war d l h | None => h end
          | _ => h
          end
      | _ => h
      end
  | _ => h
  end.

Definition adopt_heap (c : bool) (w : word) (h : gmap blk block) : gmap blk block :=
  if c then adopted w h else h.

Definition adopt_pre (c : bool) (w : word) (h : gmap blk block) : Prop :=
  c = true → ∃ b k war d l, w = WPtr b ∧ h !! b = Some (Block 0 [WPtr k]) ∧
    h !! k = Some (Block 0 [war; d]) ∧ arr_elems h war = Some l ∧ k ≠ b ∧
    (∀ ar, war = WPtr ar → ar ≠ b ∧ ar ≠ k).
Global Arguments adopt_pos : simpl never.
Global Arguments adopt_heap : simpl never.

Lemma adopted_eq b k war d l h :
  h !! b = Some (Block 0 [WPtr k]) → h !! k = Some (Block 0 [war; d]) → arr_elems h war = Some l →
  adopted (WPtr b) h = adopt_res b k war d l h.
Proof. move=> Hb Hk Hl /=. by rw Hb Hk Hl. Qed.

Lemma arr_elems_insert h b bl war l :
  h !! b = None → arr_elems h war = Some l → arr_elems (<[b := bl]> h) war = Some l.
Proof.
  move=> Hb. case: war => //= ar. case E: (h !! ar) => [bl'|] //. case: bl' E => t fs E.
  rw lookup_insert_ne; last by move=> ?; subst; congruence. by rw E.
Qed.

Section adopt.
  Context `{!typeG Σ}.

  Lemma heap_own_adopt L h b k war d l :
    h !! b = Some (Block 0 [WPtr k]) → h !! k = Some (Block 0 [war; d]) → arr_elems h war = Some l →
    k ≠ b → (∀ ar, war = WPtr ar → ar ≠ b ∧ ar ≠ k) →
    heap_own L h ==∗ heap_own L (adopt_res b k war d l h).
  Proof.
    move=> Hb Hk Hl Hkb Har. rw /heap_own /adopt_res.
    have Hord : ∀ fs, ordinary_block (Block 0 fs) by move=> fs; rw /ordinary_block /parray_tag /=; lia.
    have Hno : ¬ ordinary_block (Block parray_tag (d :: l)) by rw /ordinary_block /=; lia.
    iIntros "H".
    iDestruct (big_sepM_delete _ _ b with "H") as "[[%Hdb Hbo] H]"; first exact Hb.
    iDestruct (big_sepM_delete _ _ k with "H") as "[[%Hdk Hko] H]"; first by rw lookup_delete_ne.
    rw !blk_own_ordinary //.
    iAssert (|==> parray_at L (addr_of L b) l d ∗
      ([∗ map] b0↦blk ∈ delete b (delete k (match war with WPtr ar => delete ar h | _ => h end)),
         ⌜b0 ∈ dom (vl_addr L)⌝ ∗ blk_own L (addr_of L b0) blk))%I with "[Hbo Hko H]" as ">[Hp H]".
    { case: war Hk Hl Har => [n|ar|t|c|c|bi ki] Hk Hl Har; try discriminate Hl.
      - simpl in Hl. case Ear: (h !! ar) Hl => [bl'|] //. case: bl' Ear => t fs Ear. case: t Ear => // Ear [<-].
        have [Hab Hak] := Har ar eq_refl.
        iDestruct (big_sepM_delete _ _ ar with "H") as "[[%Hda Hao] H]"; first by rw !lookup_delete_ne.
        rw blk_own_ordinary //.
        iMod (parray_adopt L (addr_of L b) k (WPtr ar) d fs with "[$Hbo $Hko Hao]") as "Hp".
        { iSplit; first done. rw /elems_own. by iFrame. }
        iModIntro. iFrame "Hp".
        have -> : delete b (delete k (delete ar h)) = delete ar (delete k (delete b h)); last done.
        apply: map_eq => i. rw !lookup_delete. repeat case_decide; congruence.
      - case: t Hk Hl Har => [|p|p] Hk Hl Har; [|discriminate Hl..]. case: Hl => <-.
        iMod (parray_adopt L (addr_of L b) k (WAtom 0) d [] with "[$Hbo $Hko]") as "Hp".
        { iSplit; first done. by rw /elems_own. }
        iModIntro. iFrame "Hp".
        have -> : delete b (delete k h) = delete k (delete b h); last done.
        apply: map_eq => i. rw !lookup_delete. repeat case_decide; congruence. }
    iModIntro. rw -insert_delete_eq. iApply big_sepM_insert; first exact: lookup_delete_eq.
    iFrame "H". iSplit; first done. rw blk_own_pseudo // /pseudo_own /= decide_True //.
  Qed.

  Lemma heap_own_adopt_heap L c w h :
    adopt_pre c w h → heap_own L h ==∗ heap_own L (adopt_heap c w h).
  Proof.
    rw /adopt_heap. case: c => [Hp|_]; last by iIntros "$".
    case: (Hp eq_refl) => b [k [war [d [l [-> [Hb [Hk [Hl [Hkb Har]]]]]]]]].
    rw (adopted_eq _ _ _ _ _ _ Hb Hk Hl). exact: heap_own_adopt.
  Qed.

  (** The heap of the postcondition of the dispatch function that runs
      MAKEBLOCK1 (vm_loop.c): the heap after the adoption when there is
      one. *)
  Lemma subsume_heap_own_adopt A L1 h1 (L2 : A → vmlay) c w h2 T :
    (∃ x, ⌜L1 = L2 x⌝ ∗ ⌜h1 = h2 x⌝ ∗ ⌜adopt_pre (c x) (w x) h1⌝ ∗ T x)
    ⊢ subsume (heap_own L1 h1) (={⊤}=) (λ x, heap_own (L2 x) (adopt_heap (c x) (w x) (h2 x))) T.
  Proof.
    iIntros "[% [-> [-> [%Hp HT]]]] H". rw /subsume lm_fupd_eq.
    iMod (heap_own_adopt_heap with "H") as "H"; first exact Hp.
    iModIntro. iExists _. iFrame.
  Qed.
  Definition subsume_heap_own_adopt_inst := [instance subsume_heap_own_adopt].
  Global Existing Instance subsume_heap_own_adopt_inst | 10.
End adopt.

(** ** The views of the arguments of a call, in a heap and a larger one *)

Lemma arr_eval_mono {A} as_int (v1 v2 : A → option (list A * A)) op args r :
  (∀ x p, v1 x = Some p → v2 x = Some p) →
  arr_eval as_int v1 op args = Some r → arr_eval as_int v2 op args = Some r.
Proof.
  move=> Hv. case: op; case: args => [|t [|i [|z [|? ?]]]] //=;
    repeat match goal with |- context [v1 ?t] => let E := fresh in case E: (v1 t) => [p|] //; rw (Hv _ _ E) end;
    done.
Qed.

Lemma arr_view_sub h1 h op w p : h1 ⊆ h → arr_view op h1 w = Some p → arr_view op h w = Some p.
Proof.
  move=> Hs.
  have Hl : ∀ b bl, h1 !! b = Some bl → h !! b = Some bl by move=> b bl E; exact: lookup_weaken E Hs.
  have Hh : ∀ w p, arr_handle h1 w = Some p → arr_handle h w = Some p.
  { case=> //= b q. case E: (h1 !! b) => [bl|] //. by rw (Hl _ _ E). }
  have He : ∀ w l, arr_elems h1 w = Some l → arr_elems h w = Some l.
  { case=> //= b q. case E: (h1 !! b) => [bl|] //. by rw (Hl _ _ E). }
  have Hp : ∀ w p, arr_plain h1 w = Some p → arr_plain h w = Some p.
  { case=> //= b q. case E: (h1 !! b) => [bl|] //. rw (Hl _ _ E).
    case: bl E => t fs E. case: t E => // E. case: fs E => [|w1 [|? ?]] E //. case: w1 E => // k E.
    case Ek: (h1 !! k) => [bk|] //. rw (Hl _ _ Ek). case: bk Ek => t fs Ek. case: t Ek => // Ek.
    case: fs Ek => [|war [|d [|]]] //= Ek. case El: (arr_elems h1 war) => [l|] //=. by rw (He _ _ El). }
  have Hro : ∀ w p, arr_ro h1 w = Some p → arr_ro h w = Some p.
  { move=> w' p'. rw /arr_ro. case E1: (arr_handle h1 w') => [r|]; first by rw (Hh _ _ E1).
    move=> E2. rw (Hp _ _ E2). case: w' E1 E2 => //= b. case E: (h1 !! b) => [bl|] //. rw (Hl _ _ E).
    case: bl E => t fs E. case: t E => // E. case: fs E => [|w1 [|? ?]] E //=. }
  case: op => /=; first [exact: Hh | exact: Hro].
Qed.

Lemma arr_words_ok_sub h1 h op ws : h1 ⊆ h → arr_words_ok h1 op ws → arr_words_ok h op ws.
Proof.
  rw arr_words_ok_unseal /arr_words_ok_def /arr_eval_words => Hs [r Hr]. exists r.
  apply: arr_eval_mono Hr => w p. exact: arr_view_sub.
Qed.

Lemma arr_call_result_ok op h ws w h2 : arr_call_result op h ws w h2 → arr_words_ok h op ws.
Proof.
  rw arr_call_result_unseal arr_words_ok_unseal /arr_call_result_def /arr_words_ok_def.
  case: (arr_eval_words op h ws) => //.
Qed.

Lemma collect_subseteq ws h h' : collect ws h h' → h' ⊆ h.
Proof. move=> [R [_ [_ ->]]]. exact: map_filter_subseteq. Qed.

Section loop.
  Context (prog lit : list Z) (acc : Z) (gdp : iroots) (cap : nat) (σ0 : state).

  Lemma reach_pa_refl : Z.of_nat cap < stack_max → reach_pa prog lit acc gdp cap σ0 σ0 cap.
  Proof. move=> Hb. exists cap. split_and!; [lia|done|exact: rtc_refl]. Qed.

  Lemma cap_rtc_pa (x y : state * nat) :
    rtc (cap_step_pa prog lit acc gdp) x y → rtc (vm_step_pa prog lit acc gdp) x.1 y.1.
  Proof.
    elim=> [z|z1 z2 z3 H12 _ IH]; first exact: rtc_refl.
    apply: rtc_l; last exact: IH. exact: cap_step_pa_vm_step H12.
  Qed.

  Lemma reach_pa_rtc σ m : reach_pa prog lit acc gdp cap σ0 σ m → rtc (vm_step_pa prog lit acc gdp) σ0 σ.
  Proof. move=> [c [_ [_ Hr]]]. exact: (cap_rtc_pa _ _ Hr). Qed.

  Lemma safe_cap_pa pc stk a e x h m :
    vm_safe_pa prog lit acc gdp cap σ0 → reach_pa prog lit acc gdp cap σ0 (St pc stk a e x h) m →
    (length stk + 6 ≤ m)%nat.
  Proof. rw vm_safe_pa_unseal => Hs [c [Hc [Hb Hr]]]. case: (Hs _ _ Hr Hb) => /= ? _. lia. Qed.

  Lemma safe_pc_pa pc stk a e x h m :
    vm_safe_pa prog lit acc gdp cap σ0 → reach_pa prog lit acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc ∧ (Z.to_nat pc < length prog)%nat.
  Proof.
    rw vm_safe_pa_unseal => Hs [c [_ [Hb Hr]]]. have [n Hn] : ∃ n, operand prog pc = Some n.
    { case: (Hs _ _ Hr Hb) => _ [[/= Hf _] |[op' [σ' [_ [/= Ho _]]]]]; eauto. }
    case: (operand_inv _ _ _ Hn) => ? Hl. split; [done|]. exact: lookup_lt_Some Hl.
  Qed.

  (** At a state that neither calls nor adopts, the hypothesis is that of
      the machine with primitive integers. *)
  Lemma safe_here_pa σ m :
    vm_safe_pa prog lit acc gdp cap σ0 → reach_pa prog lit acc gdp cap σ0 σ m →
    (∀ op, operand prog σ.(st_pc) = Some (Z.of_nat (opcode_number op)) →
       camlcall_kn op = None ∧ ¬ adopt_at prog lit op (fetched σ)) →
    safe_here_pi prog acc gdp σ m.
  Proof.
    rw vm_safe_pa_unseal => Hs [c [Hc [Hb Hr]]] Hop. exists c. split_and! => //.
    case: (Hs _ _ Hr Hb) => Hcap [Hf|[op [σ' [Hin [Ho [Hh [Hco [Hcf [Hn Hp]]]]]]]]]; split => //; first by left.
    have [Hk Hna] := Hop _ Ho.
    right. exists op, σ'. split_and!.
    - exact: loop_ops_pa_pi Hin Hk.
    - exact Ho.
    - exact: handler_pa_pi Hk Hna Hh.
    - exact: proj1 Hco.
    - exact Hcf.
    - move=> Hne σ'' H Hg. exact: Hn Hne σ'' (hpa_pi _ _ _ _ _ _ _ Hna H) Hg.
    - move=> σ'' H. exact: Hp _ (hpa_pi _ _ _ _ _ _ _ Hna H).
  Qed.

  Lemma safe_here_pa_at pc stk a e x h m op :
    vm_safe_pa prog lit acc gdp cap σ0 → reach_pa prog lit acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) →
    camlcall_kn op = None → ¬ adopt_at prog lit op (St (pc + 1) stk a e x h) →
    safe_here_pi prog acc gdp (St pc stk a e x h) m.
  Proof.
    move=> Hs Hr Hpc Hl Hk Hna. apply: safe_here_pa Hs Hr _ => op' /= Ho.
    rw (operand_lookup _ _ _ Hpc Hl) in Ho. case: Ho => /Nat2Z.inj Heq. rw -(opcode_number_inj _ _ Heq). by split.
  Qed.

  (** The opcode at [pc] is not one of the loop: unreachable. *)
  Lemma safe_default_pa pc stk a e x h m n :
    vm_safe_pa prog lit acc gdp cap σ0 → reach_pa prog lit acc gdp cap σ0 (St pc stk a e x h) m →
    prog !! Z.to_nat pc = Some n → n ≠ Z.of_nat (opcode_number STOP) → n ∉ loop_numbers_pa → False.
  Proof.
    move=> Hs Hr Hn Hstop Hl. have [Hpc _] := safe_pc_pa _ _ _ _ _ _ _ Hs Hr.
    move: Hs Hr. rw vm_safe_pa_unseal => Hs [c [_ [Hb Hr]]]. have Hn' := operand_lookup prog _ _ Hpc Hn.
    case: (Hs _ _ Hr Hb) => _ [[/= Hf _] |[op' [σ' [Hin [/= Ho _]]]]].
    - rw Hn' in Hf. case: Hf => ?. by apply: Hstop.
    - rw Hn' in Ho. case: Ho => E. apply: Hl. rw E. exact: loop_numbers_pa_spec.
  Qed.

  (** Extending the run. *)
  Lemma gc_rtc_pc_pa p σ1 σ2 c :
    rtc (gc_step_full gdp) σ1 σ2 →
    rtc (cap_step_pa prog lit acc gdp) (with_pc p σ1, c) (with_pc p σ2, c).
  Proof.
    elim=> [σ|σa σb σc [Hc Heq] _ IH]; [done|].
    apply: rtc_l; [|exact: IH]. apply: cappa_gc. split; [exact Hc|].
    rw Heq. by case: σa {Hc Heq IH}.
  Qed.

  Lemma reach_step_pa_gen pc stk a e x h h1 op σ' m m' :
    reach_pa prog lit acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) →
    rtc (gc_step_full gdp) (St (pc + 1) stk a e x h) (St (pc + 1) stk a e x h1) →
    handler_pa prog lit acc gdp op (St (pc + 1) stk a e x h1) σ' →
    (check_bump op (op_size prog pc) (length stk) (length σ'.(st_stack)) m ≤ m')%nat →
    Z.of_nat m' < stack_max →
    reach_pa prog lit acc gdp cap σ0 σ' m'.
  Proof.
    move=> [c [Hc [Hb Hr]]] Hpc Hop Hgc Hh Hm Hm'. have Hop' := operand_lookup prog _ _ Hpc Hop.
    exists (check_bump op (op_size prog pc) (length stk) (length σ'.(st_stack)) c).
    have Hle := check_bump_mono op (op_size prog pc) (length stk) (length σ'.(st_stack)) _ _ Hc.
    split; first lia. split; first lia.
    apply: rtc_trans; [exact: Hr|].
    apply: rtc_trans; [exact: (gc_rtc_pc_pa pc _ _ c Hgc)|].
    apply: rtc_once. exact: (cappa_handler _ _ _ _ (St pc stk a e x h1) σ' op c Hop' Hh).
  Qed.

  Lemma reach_step_pa pc stk a e x h h1 op σ' m m' :
    reach_pa prog lit acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) →
    rtc (gc_step_full gdp) (St (pc + 1) stk a e x h) (St (pc + 1) stk a e x h1) →
    ¬ adopt_at prog lit op (St (pc + 1) stk a e x h1) →
    handler_pi prog acc gdp op (St (pc + 1) stk a e x h1) σ' →
    (check_bump op (op_size prog pc) (length stk) (length σ'.(st_stack)) m ≤ m')%nat →
    Z.of_nat m' < stack_max →
    reach_pa prog lit acc gdp cap σ0 σ' m'.
  Proof. move=> Hr Hpc Hop Hgc Hna Hh. apply: reach_step_pa_gen Hr Hpc Hop Hgc _. exact: hpa_pi. Qed.

  Lemma reach_collect_pa pc stk a e x h h2 m :
    reach_pa prog lit acc gdp cap σ0 (St pc stk a e x h) m → collect (a :: e :: stk ++ ir_list gdp) h h2 →
    reach_pa prog lit acc gdp cap σ0 (St pc stk a e x h2) m.
  Proof.
    move=> [c [Hc [Hb Hr]]] Hcl. exists c. split_and! => //. apply: rtc_r; [exact: Hr|].
    apply: cappa_gc. by split.
  Qed.

  Lemma reach_gc_pa σ σ' m : reach_pa prog lit acc gdp cap σ0 σ m → rtc (gc_step_full gdp) σ σ' →
    reach_pa prog lit acc gdp cap σ0 σ' m.
  Proof.
    move=> [c [Hc [Hb Hr]]] Hg. exists c. split_and! => //.
    apply: rtc_trans; [exact: Hr|]. elim: Hg {Hr} => [σa|σa σb σc Hab _ IH]; first exact: rtc_refl.
    apply: rtc_l; [|exact: IH]. exact: cappa_gc.
  Qed.

  Lemma reach_co_run_pa pc stk a e x h op σ2 m m' :
    reach_pa prog lit acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) → op ≠ MAKEBLOCK1 →
    co_run prog acc gdp op (St (pc + 1) stk a e x h) σ2 →
    (check_bump op (op_size prog pc) (length stk) (length σ2.(st_stack)) m ≤ m')%nat →
    Z.of_nat m' < stack_max →
    reach_pa prog lit acc gdp cap σ0 σ2 m'.
  Proof.
    move=> Hr Hpc Hop Hmb [σa [σb [Ha [Hh Hb]]]] Hm Hm'.
    have Ea := gc_rtc_eq _ _ _ Ha. have Eb := gc_rtc_eq _ _ _ Hb.
    rw Ea /= in Ha Hh. have Es : σ2.(st_stack) = σb.(st_stack) by rw Eb; case: σb {Eb Hh Hb}.
    rw Es in Hm.
    have Hrb := reach_step_pa _ _ _ _ _ _ _ _ _ _ _ Hr Hpc Hop Ha (not_adopt_at _ _ _ _ Hmb) (or_introl Hh) Hm Hm'.
    exact: reach_gc_pa Hrb Hb.
  Qed.

  Lemma reach_i_run_pa pc stk a e x h op σ2 m m' :
    reach_pa prog lit acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) → op ≠ MAKEBLOCK1 →
    i_run prog acc gdp op (St (pc + 1) stk a e x h) σ2 →
    (check_bump op (op_size prog pc) (length stk) (length σ2.(st_stack)) m ≤ m')%nat →
    Z.of_nat m' < stack_max →
    reach_pa prog lit acc gdp cap σ0 σ2 m'.
  Proof.
    move=> Hr Hpc Hop Hmb [σb [Hh Hb]] Hm Hm'.
    have Eb := gc_rtc_eq _ _ _ Hb.
    have Es : σ2.(st_stack) = σb.(st_stack) by rw Eb; case: σb {Eb Hh Hb}.
    rw Es in Hm.
    have Hrb := reach_step_pa _ _ _ _ _ _ _ _ _ _ _ Hr Hpc Hop (rtc_refl _ _) (not_adopt_at _ _ _ _ Hmb)
      (or_intror (or_introl Hh)) Hm Hm'.
    exact: reach_gc_pa Hrb Hb.
  Qed.

  Lemma reach_i_run_g_pa pc stk a e x h op σ2 m m' :
    reach_pa prog lit acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) → op ≠ MAKEBLOCK1 →
    i_run_g prog acc gdp op (St (pc + 1) stk a e x h) σ2 →
    (check_bump op (op_size prog pc) (length stk) (length σ2.(st_stack)) m ≤ m')%nat →
    Z.of_nat m' < stack_max →
    reach_pa prog lit acc gdp cap σ0 σ2 m'.
  Proof.
    move=> Hr Hpc Hop Hmb [σa [σb [Ha [Hh Hb]]]] Hm Hm'.
    have Ea := gc_rtc_eq _ _ _ Ha. have Eb := gc_rtc_eq _ _ _ Hb.
    rw Ea /= in Ha Hh. have Es : σ2.(st_stack) = σb.(st_stack) by rw Eb; case: σb {Eb Hh Hb}.
    rw Es in Hm.
    have Hrb := reach_step_pa _ _ _ _ _ _ _ _ _ _ _ Hr Hpc Hop Ha (not_adopt_at _ _ _ _ Hmb)
      (or_intror (or_introl Hh)) Hm Hm'.
    exact: reach_gc_pa Hrb Hb.
  Qed.
End loop.

(** ** The calls *)

Lemma handler_pa_ccall prog lit acc gdp op k nt σ σ' :
  camlcall_kn op = Some (k, nt) → handler_pa prog lit acc gdp op σ σ' → ccall_step prog gdp k nt σ σ'.
Proof.
  move=> Hk H. inversion H; subst.
  - by rw (handler_pi_camlcall _ _ _ _ _ _ H1) in Hk.
  - discriminate Hk.
  - rw Hk in H0. by case: H0 => -> ->.
Qed.

Section ccall.
  Context (prog lit : list Z) (acc : Z) (gdp : iroots) (cap : nat) (σ0 : state).

  (** What the handler of a call needs, from the hypothesis: the stack
      arguments, the tested words, the target of the jump when one of them
      is an accumulator, the OCaml closure and its arguments when none
      is. *)
  Lemma safe_ccall_pa pc stk a e x h m op k nt :
    vm_safe_pa prog lit acc gdp cap σ0 → reach_pa prog lit acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) → camlcall_kn op = Some (k, nt) →
    (k - 1 ≤ length stk)%nat ∧ Forall (arr_tested h) (take nt (a :: stk)) ∧
    (∀ w, w ∈ take nt (a :: stk) → is_accu_word h w = Some true →
       ∃ ofs, operand prog (pc + 1) = Some ofs ∧ 0 ≤ pc + 1 + ofs ≤ Z.of_nat (length prog)) ∧
    (Forall (λ w, is_accu_word h w ≠ Some true) (take nt (a :: stk)) →
       ∃ n b bl wf, operand prog (pc + 1 + 1) = Some n ∧ 0 ≤ n ∧ ir_gdata gdp = WPtr b ∧ h !! b = Some bl ∧
         ordinary_block bl ∧ bl.(blk_fields) !! Z.to_nat n = Some wf ∧
         ∃ op', ocaml_prim_word h wf op' ∧ arr_nargs op' = k ∧ arr_words_ok h op' (take k (a :: stk))).
  Proof.
    rw vm_safe_pa_unseal => Hs [c [_ [Hb Hr]]] Hpc Hop Hk. have Hop' := operand_lookup prog _ _ Hpc Hop.
    case: (Hs _ _ Hr Hb) => _ [ [/= Hf _] |[op' [σ' [_ [/= Ho [Hh [Hc [_ [_ Hn]]]]]]]]].
    - rw Hop' in Hf. case: Hf => /Nat2Z.inj Heq. have E : op = STOP by apply: opcode_number_inj; exact Heq.
      subst op. discriminate Hk.
    - rw Hop' in Ho. case: Ho => /Nat2Z.inj Heq. have E := opcode_number_inj _ _ Heq. subst op'.
      have [Hlen Htst] := proj2 Hc _ _ Hk. simpl in Hlen, Htst.
      have Hcc := handler_pa_ccall _ _ _ _ _ _ _ _ _ Hk Hh.
      have Hn' := Hn _ Hh.
      split_and!; [done|done|..].
      + move=> w Hw Hacc. inversion Hcc as [? ? ? ? ? ? w' ofs Hw' Hacc' Hofs|? ? ? ? ? ? ? Hall Hcall]; subst.
        * exists ofs. simpl in Hn'. split; [done|lia].
        * exfalso. move: Hall => /Forall_forall /(_ w Hw). by rw Hacc.
      + move=> Hall. inversion Hcc as [? ? ? ? ? ? w' ofs Hw' Hacc'|? ? ? ? ? ? ? Hall' Hcall]; subst.
        * exfalso. move: Hall => /Forall_forall /(_ w' Hw'). by apply.
        * inversion Hcall as [? ? ? ? ? ? n bg gbl wf op0 h1 w h2 Hn0 Hn1 Hg Hbg Hgo Hwf Hpw Hna Hl Hcl Hres];
            subst.
          exists n, bg, gbl, wf. split_and!; try done. exists op0. split_and!; try done.
          apply: arr_words_ok_sub; first exact: collect_subseteq Hcl. exact: arr_call_result_ok Hres.
  Qed.

  Lemma reach_ccall_pa pc stk a e x h op k nt σ' m m' :
    reach_pa prog lit acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) → camlcall_kn op = Some (k, nt) →
    ccall_step prog gdp k nt (St (pc + 1) stk a e x h) σ' →
    (m ≤ m')%nat → Z.of_nat m' < stack_max →
    reach_pa prog lit acc gdp cap σ0 σ' m'.
  Proof.
    move=> Hr Hpc Hop Hk Hc Hm Hm'. apply: reach_step_pa_gen Hr Hpc Hop (rtc_refl _ _) _ _ Hm'.
    - exact: hpa_call Hk Hc.
    - by destruct op; try discriminate Hk.
  Qed.
End ccall.

(** ** The adoption of a literal *)

Lemma adopt_res_insert b k war d l h bl :
  k ≠ b → (∀ ar, war = WPtr ar → ar ≠ b) →
  adopt_res b k war d l (<[b := bl]> h) = adopt_res b k war d l h.
Proof.
  move=> Hkb Har. rw /adopt_res. apply: map_eq => i.
  case: (decide (i = b)) => [->|Hi]; first by rw !lookup_insert_eq.
  rw !lookup_insert_ne // !lookup_delete. case: decide => // _.
  case: war Har => [?|ar|?|?|?|? ?] Har; rw ?lookup_delete; try case: decide => // _; by rw lookup_insert_ne.
Qed.

Section adopt_run.
  Context (prog lit : list Z) (acc : Z) (gdp : iroots) (cap : nat) (σ0 : state).

  (** MAKEBLOCK1 at a position of [lit]: the C handler, after its
      collection, builds the block of the handle; the adoption of the
      literal is the step [hpa_adopt]. *)
  Lemma reach_adopt_pa pc stk a e x h h2 b tag m m' :
    vm_safe_pa prog lit acc gdp cap σ0 → reach_pa prog lit acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number MAKEBLOCK1)) →
    gc_step_full gdp (St (pc + 1) stk a e x h) (St (pc + 1) stk a e x h2) →
    handler prog MAKEBLOCK1 (St (pc + 1) stk a e x h2)
      (St (pc + 1 + 1) stk (WPtr b) e x (<[b := Block tag [a]]> h2)) →
    pc ∈ lit → operand prog (pc + 1) = Some 0 → (m ≤ m')%nat → Z.of_nat m' < stack_max →
    adopt_pre true (WPtr b) (<[b := Block tag [a]]> h2) ∧
    reach_pa prog lit acc gdp cap σ0
      (St (pc + 1 + 1) stk (WPtr b) e x (adopted (WPtr b) (<[b := Block tag [a]]> h2))) m'.
  Proof.
    move=> Hs [c [Hc [Hb Hr]]] Hpc Hop [Hcl _] Hh Hlit Hop0 Hm Hm'.
    have [Hfr ->] : h2 !! b = None ∧ tag = 0.
    { inversion Hh; subst;
        repeat match goal with Hm : (_, _) ∈ _ |- _ => mem_inv Hm end.
      split; first done.
      have Ht : (<[b:=Block 0 (a :: take (1-1) (drop (1-1) stk))]> h2 : gmap blk block) !! b =
        (<[b:=Block tag [a]]> h2 : gmap blk block) !! b by congruence.
      rw !lookup_insert_eq in Ht. by case: Ht. }
    have Hr2 : rtc (cap_step_pa prog lit acc gdp) (σ0, cap) (St pc stk a e x h2, c).
    { apply: rtc_r; first exact: Hr. apply: cappa_gc. by split. }
    have Hop' := operand_lookup prog _ _ Hpc Hop.
    move: Hs. rw vm_safe_pa_unseal => Hs.
    case: (Hs _ _ Hr2 Hb) => _ [ [/= Hf _] |[op' [σ' [_ [/= Ho [Hh' _]]]]]].
    { rw Hop' in Hf. by case: Hf. }
    rw Hop' in Ho. case: Ho => /Nat2Z.inj Heq.
    have E : op' = MAKEBLOCK1 by apply: opcode_number_inj; rw -Heq. subst op'.
    have Had : adopt_at prog lit MAKEBLOCK1 (St (pc + 1) stk a e x h2).
    { split_and! => //=. by have -> : pc + 1 - 1 = pc by lia. }
    inversion Hh' as [? ? ? Hna|? ? ? ? ? k war d l b0 Hl Ho Hk Hel Hok|]; subst.
    - exfalso. exact: Hna Had.
    - have Hkb : k ≠ b by move=> ?; subst; congruence.
      have Hk' : (<[b:=Block 0 [WPtr k]]> h2 : gmap blk block) !! k = Some (Block 0 [war; d])
        by rw lookup_insert_ne.
      have Hl' := arr_elems_insert _ b (Block 0 [WPtr k]) _ _ Hfr Hel.
      have Har : ∀ ar, war = WPtr ar → ar ≠ b ∧ ar ≠ k.
      { move=> ar ?; subst war. split.
        - move=> ?; subst ar. move: Hel => /=. by rw Hfr.
        - move=> ?; subst ar. case: Hok => _ /(_ k eq_refl) [Hw _]. by apply: (Hw (WPtr k)); first left. }
      split.
      + move=> _. exists b, k, war, d, l. split_and! => //. by rw lookup_insert_eq.
      + rw /= lookup_insert_eq Hk' Hl' adopt_res_insert; [|done|by move=> ar /Har []].
        exists c. split_and!; [lia|done|].
        apply: rtc_r; first exact: Hr2.
        apply: (cappa_handler _ _ _ _ (St pc stk (WPtr k) e x h2) _ MAKEBLOCK1 c Hop').
        exact: hpa_adopt.
    - discriminate.
  Qed.
End adopt_run.

Lemma adopt_pos_true prog lit pc n :
  adopt_pos prog lit pc n = true →
  n = Z.of_nat (opcode_number MAKEBLOCK1) ∧ pc ∈ lit ∧ operand prog (pc + 1) = Some 0.
Proof. rw /adopt_pos. by case: bool_decide_reflect. Qed.

Lemma not_adopt_pos prog lit pc n op σ :
  σ.(st_pc) = pc + 1 → n = Z.of_nat (opcode_number op) → adopt_pos prog lit pc n = false →
  ¬ adopt_at prog lit op σ.
Proof.
  move=> Hpc -> Ha [E [Hl Ho]]. subst op. move: Ha. rw /adopt_pos bool_decide_eq_false => Ha. apply: Ha.
  rw Hpc in Hl Ho. split_and! => //. by have <- : pc + 1 - 1 = pc by lia.
Qed.

(** The precondition of MAKEBLOCK1: its tag is 0 at an adoption
    position. *)
Lemma pre_MAKEBLOCK1_pa prog lit acc gdp cap σ0 pc stk a e x h m :
  vm_safe_pa prog lit acc gdp cap σ0 → reach_pa prog lit acc gdp cap σ0 (St pc stk a e x h) m →
  0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number MAKEBLOCK1)) →
  ∃ tag, operand prog (pc + 1) = Some tag ∧ 0 ≤ tag < 256.
Proof.
  move=> Hs Hr Hpc Hl.
  destruct (decide (pc ∈ lit ∧ operand prog (pc + 1) = Some 0)) as [Had|Hna].
  { exists 0. split; [exact: proj2 Had|lia]. }
  have Hsh := safe_here_pa_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr Hpc Hl eq_refl
    ltac:(move=> [_ [Hlit Ho]]; apply: Hna; split; [by have <- : pc + 1 - 1 = pc by lia | done]).
  case: (safe_step_pi _ _ _ _ _ _ _ _ _ _ MAKEBLOCK1 Hsh Hpc Hl ltac:(discriminate)
          ltac:(reflexivity) ltac:(reflexivity) ltac:(discriminate)) => σ' [Hh [Hc _]].
  case: Hh => [ [ [Hh|Hh] |Hh] |Hh]; try by apply: pre_MAKEBLOCK1; [exact Hh|exact Hc].
  all: inversion Hh; subst; repeat match goal with Hm : (_, _) ∈ _ |- _ => mem_inv Hm end.
Qed.

Section ccall_pre.
  Context (prog lit : list Z) (acc : Z) (gdp : iroots) (cap : nat) (σ0 : state).
  Context (pc : Z) (stk : list word) (a e : word) (x : Z) (h : gmap blk block) (m : nat).
  Context (Hs : vm_safe_pa prog lit acc gdp cap σ0)
    (Hr : reach_pa prog lit acc gdp cap σ0 (St pc stk a e x h) m) (Hpc : 0 ≤ pc).

  Local Abbreviation J := (∃ ofs, operand prog (pc + 1) = Some ofs ∧ 0 ≤ pc + 1 + ofs ≤ Z.of_nat (length prog)).
  Local Abbreviation SLOT k ws := (∃ n b bl wf, operand prog (pc + 1 + 1) = Some n ∧ 0 ≤ n ∧
    ir_gdata gdp = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! Z.to_nat n = Some wf ∧
    ∃ op, ocaml_prim_word h wf op ∧ arr_nargs op = k ∧ arr_words_ok h op ws).

  Lemma pre_ccall1 :
    prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number CHECKCAMLCALL1)) →
    arr_tested h a ∧ (is_accu_word h a = Some true → J) ∧ (is_accu_word h a ≠ Some true → SLOT 1%nat [a]).
  Proof.
    move=> Hl. have [_ [Ht [Hj Hc]]] := safe_ccall_pa _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr Hpc Hl eq_refl.
    simpl in *. inversion Ht. split_and! => // ?.
    - apply: Hj => //. by left.
    - apply: Hc. by repeat constructor.
  Qed.

  Lemma pre_ccall2 :
    prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number CHECKCAMLCALL2)) →
    arr_tested h a ∧ ∃ y rest, stk = y :: rest ∧ (is_accu_word h a ≠ Some true → arr_tested h y) ∧
      (is_accu_word h a = Some true → J) ∧ (is_accu_word h y = Some true → J) ∧
      (is_accu_word h a ≠ Some true → is_accu_word h y ≠ Some true → SLOT 2%nat [a; y]).
  Proof.
    move=> Hl. have [Hk [Ht [Hj Hc]]] := safe_ccall_pa _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr Hpc Hl eq_refl.
    case: stk Hk Ht Hj Hc => [|y rest] /= Hk Ht Hj Hc; first lia.
    inversion Ht as [|? ? ? Ht2]; subst. inversion Ht2; subst.
    split; first done. exists y, rest. split_and! => // ?.
    - apply: Hj => //. by left.
    - apply: Hj => //. by right; left.
    - move=> ?. apply: Hc. by repeat constructor.
  Qed.

  Lemma pre_ccall2_1 :
    prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number CHECKCAMLCALL2_1)) →
    arr_tested h a ∧ ∃ y rest, stk = y :: rest ∧
      (is_accu_word h a = Some true → J) ∧ (is_accu_word h a ≠ Some true → SLOT 2%nat [a; y]).
  Proof.
    move=> Hl. have [Hk [Ht [Hj Hc]]] := safe_ccall_pa _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr Hpc Hl eq_refl.
    case: stk Hk Ht Hj Hc => [|y rest] /= Hk Ht Hj Hc; first lia.
    inversion Ht; subst.
    split; first done. exists y, rest. split_and! => // ?.
    - apply: Hj => //. by left.
    - apply: Hc. by repeat constructor.
  Qed.

  Lemma pre_ccall3_1 :
    prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number CHECKCAMLCALL3_1)) →
    arr_tested h a ∧ ∃ y z rest, stk = y :: z :: rest ∧ (is_accu_word h a ≠ Some true → arr_tested h y) ∧
      (is_accu_word h a = Some true → J) ∧ (is_accu_word h y = Some true → J) ∧
      (is_accu_word h a ≠ Some true → is_accu_word h y ≠ Some true → SLOT 3%nat [a; y; z]).
  Proof.
    move=> Hl. have [Hk [Ht [Hj Hc]]] := safe_ccall_pa _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr Hpc Hl eq_refl.
    case: stk Hk Ht Hj Hc => [|y [|z rest]] /= Hk Ht Hj Hc; try lia.
    inversion Ht as [|? ? ? Ht2]; subst. inversion Ht2; subst.
    split; first done. exists y, z, rest. split_and! => // ?.
    - apply: Hj => //. by left.
    - apply: Hj => //. by right; left.
    - move=> ?. apply: Hc. by repeat constructor.
  Qed.
End ccall_pre.

(** ** Tactics of the dispatch functions

    As those of LoopInt63.v, for the hypothesis [vm_safe_pa] and the run
    [reach_pa]. *)

Ltac vm_default_pa :=
  exfalso;
  match goal with
  | Hs : vm_safe_pa ?prog _ _ _ _ _, Hr : reach_pa _ _ _ _ _ _ (St ?pc _ _ _ _ _) _,
    Hl : ?prog !! Z.to_nat ?pc = Some ?n |- _ =>
      apply: (safe_default_pa _ _ _ _ _ _ _ _ _ _ _ _ _ n Hs Hr Hl); [simpl; lia|];
      first
        [ apply: not_loop_number_pa_big; unfold loop_max_pa; lia
        | let hi := lazymatch goal with
                    | H : context [n ≤ ?hi] |- _ => hi | _ => constr:(loop_max_pa) end in
          let lo := lazymatch goal with
                    | H : context [?lo < n] |- _ => lo | _ => constr:(-1) end in
          apply: (not_loop_number_pa n lo hi); [lia | unfold loop_max_pa; lia |];
          vm_compute filter;
          repeat (apply (proj2 (not_elem_of_cons _ _ _)); split; [assumption|]);
          apply not_elem_of_nil ]
  end.

(** The preconditions of the handlers of the calls. *)
Ltac vm_ccall_pre_pa Hs Hr Hpc Hl pc op :=
  let H := fresh "Hcc" in
  lazymatch op with
  | CHECKCAMLCALL1 => have H := pre_ccall1 _ _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr Hpc Hl
  | CHECKCAMLCALL2 => have H := pre_ccall2 _ _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr Hpc Hl
  | CHECKCAMLCALL2_1 => have H := pre_ccall2_1 _ _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr Hpc Hl
  | CHECKCAMLCALL3_1 => have H := pre_ccall3_1 _ _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr Hpc Hl
  end;
  let E1 := fresh "E1" in
  assert (E1 : Z.to_nat (pc + 1) = (Z.to_nat pc + 1)%nat) by lia;
  rw -?E1; simpl in H;
  first [ exact H | exact (proj1 H) | exact (proj2 H) | (decompose [and] H; ccall_specialize; assumption)
        | (ccall_destruct; eassumption) ].

Ltac vm_loop_pre_pa :=
  vm_prog_eq;
  match goal with
  | Hs : vm_safe_pa ?prog ?lit ?acc ?gdp ?cap ?σ0,
    Hr : reach_pa ?prog ?lit ?acc ?gdp ?cap ?σ0 (St ?pc ?stk ?a ?e ?x ?h) ?m |- ?G =>
    lazymatch G with
    | rtc _ _ _ => fail
    | reach_pa _ _ _ _ _ _ _ _ => fail
    | final _ _ _ => fail
    | adopt_pre _ _ _ => fail
    | vm_unreachable => vm_default_pa
    | _ =>
        let Hpc := fresh "Hpc" in
        destruct (safe_pc_pa _ _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr) as [Hpc _];
        first
          [ match goal with
            | Hl : prog !! Z.to_nat pc = Some ?k |- _ =>
                let op := vm_loop_op k in
                let kn := eval vm_compute in (camlcall_kn op) in
                lazymatch kn with
                | Some _ => vm_ccall_pre_pa Hs Hr Hpc Hl pc op
                | None =>
                lazymatch op with
                | MAKEBLOCK1 =>
                    first
                      [ have := safe_cap_pa _ _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr; rw ?/stack_free; lia
                      | let E1 := fresh "E1" in
                        assert (E1 : Z.to_nat (pc + 1) = (Z.to_nat pc + 1)%nat) by lia;
                        rw -?E1;
                        solve [eapply (pre_MAKEBLOCK1_pa _ _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr Hpc Hl)]
                      | assumption ]
                | _ =>
                    let Hsh := fresh "Hsh" in
                    have Hsh := safe_here_pa_at _ _ _ _ _ _ _ _ _ _ _ _ _ op Hs Hr Hpc Hl eq_refl
                                  (not_adopt_at _ _ op _ ltac:(discriminate));
                    vm_loop_pre_core
                end
                end
            end
          | (* no opcode yet: STOP, the bytecode, the capacity *)
            lazymatch G with _ ≠ Z.of_nat (opcode_number _) => simpl; lia end
          | assumption
          | have [? ?] := safe_pc_pa _ _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr; lia
          | have := safe_cap_pa _ _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr; rw ?/stack_free; lia ]
    end
  end.

Ltac vm_pc_nonneg_pa :=
  match goal with
  | Hs : vm_safe_pa _ _ _ _ _ _, Hr : reach_pa _ _ _ _ _ _ _ _ |- _ =>
      have [? _] := safe_pc_pa _ _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr; simpl; lia
  end.

Ltac vm_bump_pa :=
  first [ rw /op_size /check_bump /stack_threshold /=; rw ?Nat.ltb_irrefl;
          rw ?length_app ?length_cons ?length_drop ?length_take ?length_map /=; lia
        | eapply bump_ensure;
            [ vm_pc_nonneg_pa
            | match goal with H : ?l !! ?i = Some _ |- ?l !! ?j = Some _ =>
                let E := fresh "E" in assert (E : j = i) by lia; rw E; exact H end
            | rw /stack_threshold; lia | simpl; lia ]
        | eapply bump_force; [first [by left | by right] | eassumption | eassumption]
        | eapply bump_int63; [first [left; by eexists | right; by eexists] | eassumption | eassumption] ].

(** Not an adoption: another opcode, or MAKEBLOCK1 with [adopt_pos] false. *)
Ltac vm_not_adopt :=
  first [ apply: not_adopt_at; discriminate
        | match goal with Ea : adopt_pos _ _ _ _ = false |- _ =>
            apply: (not_adopt_pos _ _ _ _ _ _ _ _ Ea); [simpl; lia | first [reflexivity | simpl; lia]] end ].

Ltac vm_rtc_gc := first [eassumption | (apply: rtc_once; eassumption) | apply: rtc_refl].

Ltac vm_reach_step_pa :=
  match goal with
  | H : handler _ ?op _ _ |- _ =>
      eapply (reach_step_pa _ _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg_pa | eassumption | vm_rtc_gc | vm_not_adopt
        | left; left; left; left; exact H | vm_bump_pa | vm_stack_max ]
  | H : handler_x _ ?op _ _ |- _ =>
      eapply (reach_step_pa _ _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg_pa | eassumption | vm_rtc_gc | vm_not_adopt
        | left; left; left; right; exact H | vm_bump_pa | vm_stack_max ]
  | H : handler_y _ _ _ ?op _ _ |- _ =>
      eapply (reach_step_pa _ _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg_pa | eassumption | vm_rtc_gc | vm_not_adopt
        | left; left; right; exact H | vm_bump_pa | vm_stack_max ]
  | H : ∀ _ : Z, handler_y _ _ _ ?op _ _ |- _ =>
      eapply (reach_step_pa _ _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg_pa | eassumption | vm_rtc_gc | vm_not_adopt
        | left; left; right; exact (H _) | vm_bump_pa | vm_stack_max ]
  | H : ∀ _ : Z, handler_z _ _ _ ?op _ _ |- _ =>
      eapply (reach_step_pa _ _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg_pa | eassumption | vm_rtc_gc | vm_not_adopt
        | left; right; exact (H _) | vm_bump_pa | vm_stack_max ]
  | H : handler_z _ _ _ ?op _ _ |- _ =>
      eapply (reach_co_run_pa _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg_pa | eassumption | discriminate
        | eexists _, _; split; [eassumption | split; [right; exact H | eassumption]]
        | vm_bump_pa | vm_stack_max ]
  | H : co_run _ _ _ ?op _ _ |- _ =>
      eapply (reach_co_run_pa _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg_pa | eassumption | discriminate | exact H | vm_bump_pa | vm_stack_max ]
  | H : handler_u _ _ ?op _ _ |- _ =>
      eapply (reach_step_pa _ _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg_pa | eassumption | vm_rtc_gc | vm_not_adopt
        | right; right; exact H | vm_bump_pa | vm_stack_max ]
  | H : ∀ _ : Z, i_run _ _ _ ?op _ _ |- _ =>
      eapply (reach_i_run_pa _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg_pa | eassumption | discriminate | exact (H _) | vm_bump_pa | vm_stack_max ]
  | H : ∀ _ : Z, i_run_g _ _ _ ?op _ _ |- _ =>
      eapply (reach_i_run_g_pa _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg_pa | eassumption | discriminate | exact (H _) | vm_bump_pa | vm_stack_max ]
  | H : ccall_step _ _ _ _ _ _, Hl : _ !! Z.to_nat _ = Some ?k |- _ =>
      let op := vm_loop_op k in
      eapply (reach_ccall_pa _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg_pa | eassumption | reflexivity | exact H | simpl; lia | vm_stack_max ]
  end.

(** MAKEBLOCK1 at an adoption position: the heap after [parray_adopt]. *)
Ltac vm_adopt_pa :=
  match goal with
  | Ea : adopt_pos _ _ _ _ = true, Hs : vm_safe_pa _ _ _ _ _ _, Hr : reach_pa _ _ _ _ _ _ _ _,
    Hg : gc_step_full _ _ _, Hh : handler _ MAKEBLOCK1 _ _ |- _ =>
      let En := fresh "En" in let Hlit := fresh "Hlit" in let Ho := fresh "Ho" in
      have [En [Hlit Ho]] := adopt_pos_true _ _ _ _ Ea;
      lazymatch goal with
      | |- adopt_pre _ _ _ => eapply proj1
      | |- reach_pa _ _ _ _ _ _ _ _ => eapply proj2
      end;
      apply: (reach_adopt_pa _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr);
      [ vm_pc_nonneg_pa | eassumption | exact Hg | exact Hh | exact Hlit | exact Ho | first [simpl; lia | apply le_n] | vm_stack_max ]
  | Ea : adopt_pos _ _ _ _ = true |- _ =>
      exfalso; have [? _] := adopt_pos_true _ _ _ _ Ea; simpl in *; lia
  end.

Ltac vm_adopt_case :=
  match goal with
  | |- context [adopt_pos ?p ?l ?pc ?n] =>
      let Ea := fresh "Ea" in
      case Ea: (adopt_pos p l pc n);
      [ solve [vm_adopt_pa]
      | try rw /adopt_heap; try (rw /adopt_pre; by move=> ?) ]
  end.

Ltac vm_loop_post_pa :=
  vm_prog_eq;
  try vm_adopt_case;
  first [ congruence | vm_stack_refl
        | match goal with
          | |- final _ _ _ => split; [apply: operand_lookup; [vm_pc_nonneg_pa|eassumption] | done]
          end
        | match goal with
          | |- rtc (vm_step_pa _ _ _ _) _ _ => eapply reach_pa_rtc; eassumption
          end
        | match goal with
          | |- reach_pa _ _ _ _ _ ?σ ?σ _ => apply: reach_pa_refl; vm_stack_max
          end
        | simpl in *;
          first [ done | lia
                | eapply reach_collect_pa;
                    [vm_reach_step_pa
                    | first [ eassumption | eapply collect_sub; [eassumption | set_solver] ] ]
                | vm_reach_step_pa ] ].

Ltac sidecond_hook ::=
  try (lazymatch goal with |- vm_unreachable => solve [first [vm_loop_pre_pa | vm_loop_pre_pi | vm_loop_pre]] end).
