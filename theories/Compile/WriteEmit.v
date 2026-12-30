(** * The emitter on a write-once array

    [to_memory_wo] computes what [FastEmit.to_memory_one] computes, but
    writes the words in an array, in order, with the monad of
    [Util/WriteOnceArray.v], as [Vmemitcodes.emit] writes them in a buffer.
    [to_memory_one] builds a list of the words, newest first, and reverses
    it.

    [emitM] mirrors [FastEmit.emit1] case by case: the words are pushed
    instead of consed, and the rest of the state is passed as arguments. A
    reference to a label is written as 0 and recorded in the list of
    patches. A write-once array cannot be patched, so [patch_words] writes the
    offsets in the array that [Writer.run] returns.

    The room for the words is estimated before ([size_bound]). Nothing is
    proved about the estimate: [to_memory_wo] compares it with the number of
    the words written, and falls back on [to_memory_one] if it was too small,
    or over the largest size of an array. [to_memory_wo_ok] holds in every
    case. The extracted compiler runs [to_memory_wo] (tools/vmcompiler). *)

From Stdlib Require Import List ZArith Lia.
From Stdlib Require PArray Uint63.
From MetaRocq.Utils Require Import utils.
From VMC.Util Require Import WriteOnceArray.
From VMC.Machine Require Import Opcodes PrimInt PrimArray.
From VMC.Compile Require Import Bytecodes Emit FastEmit.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Open Scope Z_scope.

(* MetaRocq has its own [rev]. *)
Local Abbreviation rev := List.rev.

(** [w ;> m] writes the word [w], then runs [m]. *)
Local Notation "w ;> m" := (Writer.bind (Writer.push w) (fun _ => m))
  (at level 99, right associativity, m at level 200).
Local Notation "'let!' ' p ':=' m 'in' k" := (Writer.bind m (fun x => match x with p => k end))
  (at level 10, p strict pattern, k at level 200).

(** [FastEmit.estate] without the words. *)
Definition mstate : Type := Z * list ldef * list patch * rtable * list Z.

Fixpoint put_tableM (lbls : list label) (k : nat) (pos : Z) (ps : list patch)
    : Writer.M Z (Z * list patch) :=
  match lbls with
  | [] => Writer.ret (pos, ps)
  | l :: lbls => 0 ;> put_tableM lbls (S k) (pos + 1) (mk_patch pos l (Z.of_nat k) :: ps)
  end.

Fixpoint emitM (fuel : nat) (insns : bytecodes) (pos : Z)
    (ds : list ldef) (ps : list patch) (rt : rtable) (sl : list Z) : Writer.M Z mstate :=
  match fuel with
  | O => Writer.ret (pos, ds, ps, rt, sl)
  | S fuel =>
  match insns with
  | [] => Writer.ret (pos, ds, ps, rt, sl)
  | Kpush :: Kacc n :: c =>
      let '(nb, c') := push_acc_chain n c 1 in
      if (3 <=? nb)%nat || ((2 <=? nb)%nat && (7 <? n)%nat) then
        op PUSHACCMANY ;> Z.of_nat n ;> Z.of_nat nb ;> emitM fuel c' (pos + 3) ds ps rt sl
      else if (n =? 0)%nat then op PUSH ;> emitM fuel c (pos + 1) ds ps rt sl
      else if (n <? 8)%nat then op PUSHACC1 + Z.of_nat n - 1 ;> emitM fuel c (pos + 1) ds ps rt sl
      else op PUSHACC ;> Z.of_nat n ;> emitM fuel c (pos + 2) ds ps rt sl
  | Kpush :: Kenvacc n :: c =>
      let '(nb, c') := push_envacc_chain n c 1 in
      if (3 <=? nb)%nat || ((2 <=? nb)%nat && (3 <? n)%nat) then
        op PUSHENVACCMANY ;> Z.of_nat (n + 1 - nb) ;> Z.of_nat nb ;> emitM fuel c' (pos + 3) ds ps rt sl
      else if (n <=? 3)%nat then op PUSHENVACC0 + Z.of_nat n ;> emitM fuel c (pos + 1) ds ps rt sl
      else op PUSHENVACC ;> Z.of_nat n ;> emitM fuel c (pos + 2) ds ps rt sl
  | Kpush :: Koffsetclosure ofs :: c =>
      if (ofs <=? 1)%nat then op PUSHOFFSETCLOSURE0 + Z.of_nat ofs ;> emitM fuel c (pos + 1) ds ps rt sl
      else op PUSHOFFSETCLOSURE ;> Z.of_nat ofs ;> emitM fuel c (pos + 2) ds ps rt sl
  | Kpush :: Kgetglobal kn :: c =>
      let '(id, rt1) := rt_enter (Reloc_getglobal kn) rt in
        op PUSHGETGLOBAL ;> Z.of_nat id ;> emitM fuel c (pos + 2) ds ps rt1 ((pos + 1) :: sl)
  | Kpush :: Kconst cst :: c =>
      match cst with
      | Const_b0 i =>
          if is_immed i then
            if (i <=? 3)%nat then op PUSHCONST0 + Z.of_nat i ;> emitM fuel c (pos + 1) ds ps rt sl
            else op PUSHCONSTINT ;> Z.of_nat i ;> emitM fuel c (pos + 2) ds ps rt sl
          else let '(id, rt1) := rt_enter (Reloc_const (Const_b0 i)) rt in
            op PUSHGETGLOBAL ;> Z.of_nat id ;> emitM fuel c (pos + 2) ds ps rt1 ((pos + 1) :: sl)
      | _ => let '(id, rt1) := rt_enter (Reloc_const cst) rt in
        op PUSHGETGLOBAL ;> Z.of_nat id ;> emitM fuel c (pos + 2) ds ps rt1 ((pos + 1) :: sl)
      end
  | Kpushfields 1 :: c =>
      if is_accu_dead c then op GETFIELD0 ;> emitM fuel (Kpush :: c) (pos + 1) ds ps rt sl
      else op PUSHFIELDS ;> Z.of_nat 1 ;> emitM fuel c (pos + 2) ds ps rt sl
  | Kpop n :: Kjump :: c =>
      op RETURN ;> Z.of_nat n ;> emitM fuel c (pos + 2) ds ps rt sl
  | i :: c =>
      match i with
      | Klabel lbl =>
          (* through [bind], as the other cases, so that the extracted function
             takes the array as an argument *)
          let! 'd := Writer.ret (mk_ldef lbl pos) in emitM fuel c pos (d :: ds) ps rt sl
      | Kacc n =>
          if (n <? 8)%nat then op ACC0 + Z.of_nat n ;> emitM fuel c (pos + 1) ds ps rt sl
          else op ACC ;> Z.of_nat n ;> emitM fuel c (pos + 2) ds ps rt sl
      | Kenvacc n =>
          if (n <=? 3)%nat then op ENVACC0 + Z.of_nat n ;> emitM fuel c (pos + 1) ds ps rt sl
          else op ENVACC ;> Z.of_nat n ;> emitM fuel c (pos + 2) ds ps rt sl
      | Koffsetclosure ofs =>
          if (ofs <=? 1)%nat then op OFFSETCLOSURE0 + Z.of_nat ofs ;> emitM fuel c (pos + 1) ds ps rt sl
          else op OFFSETCLOSURE ;> Z.of_nat ofs ;> emitM fuel c (pos + 2) ds ps rt sl
      | Kpush =>
          op PUSH ;> emitM fuel c (pos + 1) ds ps rt sl
      | Kpop n =>
          op POP ;> Z.of_nat n ;> emitM fuel c (pos + 2) ds ps rt sl
      | Kpush_retaddr lbl =>
          op PUSH_RETADDR ;> 0 ;> emitM fuel c (pos + 2) ds (mk_patch (pos + 1) lbl 0 :: ps) rt sl
      | Kshort_apply n =>
          op APPLY1 + Z.of_nat n - 1 ;> emitM fuel c (pos + 1) ds ps rt sl
      | Kapply n =>
          op APPLY ;> Z.of_nat n ;> emitM fuel c (pos + 2) ds ps rt sl
      | Kappterm n sz =>
          if (n <? 4)%nat then op APPTERM1 + Z.of_nat n - 1 ;> Z.of_nat sz ;> emitM fuel c (pos + 2) ds ps rt sl
          else op APPTERM ;> Z.of_nat n ;> Z.of_nat sz ;> emitM fuel c (pos + 3) ds ps rt sl
      | Kreturn n =>
          op RETURN ;> Z.of_nat n ;> emitM fuel c (pos + 2) ds ps rt sl
      | Kjump =>
          op RETURN ;> 0 ;> emitM fuel c (pos + 2) ds ps rt sl
      | Krestart =>
          op RESTART ;> emitM fuel c (pos + 1) ds ps rt sl
      | Kgrab n =>
          op GRAB ;> n ;> emitM fuel c (pos + 2) ds ps rt sl
      | Kgrabrec rec_arg =>
          op GRABREC ;> Z.of_nat rec_arg ;> emitM fuel c (pos + 2) ds ps rt sl
      | Kclosure lbl n =>
          op CLOSURE ;> Z.of_nat n ;> 0 ;> emitM fuel c (pos + 3) ds (mk_patch (pos + 2) lbl 0 :: ps) rt sl
      | Kclosurerec nfv init lbl_types lbl_bodies =>
          op CLOSUREREC ;> Z.of_nat #|lbl_bodies| ;> Z.of_nat nfv ;> Z.of_nat init ;>
          let! '(pos1, ps1) := put_tableM lbl_types 0 (pos + 4) ps in
          let! '(pos2, ps2) := put_tableM lbl_bodies 0 pos1 ps1 in
          emitM fuel c pos2 ds ps2 rt sl
      | Kclosurecofix nfv init lbl_types lbl_bodies =>
          op CLOSURECOFIX ;> Z.of_nat #|lbl_bodies| ;> Z.of_nat nfv ;> Z.of_nat init ;>
          let! '(pos1, ps1) := put_tableM lbl_types 0 (pos + 4) ps in
          let! '(pos2, ps2) := put_tableM lbl_bodies 0 pos1 ps1 in
          emitM fuel c pos2 ds ps2 rt sl
      | Kconst cst =>
          match cst with
          | Const_b0 i =>
              if is_immed i then
                if (i <=? 3)%nat then op CONST0 + Z.of_nat i ;> emitM fuel c (pos + 1) ds ps rt sl
                else op CONSTINT ;> Z.of_nat i ;> emitM fuel c (pos + 2) ds ps rt sl
              else let '(id, rt1) := rt_enter (Reloc_const (Const_b0 i)) rt in
                op GETGLOBAL ;> Z.of_nat id ;> emitM fuel c (pos + 2) ds ps rt1 ((pos + 1) :: sl)
          | _ => let '(id, rt1) := rt_enter (Reloc_const cst) rt in
            op GETGLOBAL ;> Z.of_nat id ;> emitM fuel c (pos + 2) ds ps rt1 ((pos + 1) :: sl)
          end
      | Kmakeblock n t =>
          if (0 <? n)%nat && (n <? 4)%nat then op MAKEBLOCK1 + Z.of_nat n - 1 ;> Z.of_nat t ;> emitM fuel c (pos + 2) ds ps rt sl
          else op MAKEBLOCK ;> Z.of_nat n ;> Z.of_nat t ;> emitM fuel c (pos + 3) ds ps rt sl
      | Kmakeswitchblock typlbl swlbl annot sz =>
          let '(id, rt1) := rt_enter (Reloc_annot annot) rt in
            op MAKESWITCHBLOCK ;> 0 ;> 0 ;> Z.of_nat id ;> Z.of_nat sz ;>
            emitM fuel c (pos + 5) ds (mk_patch (pos + 2) swlbl 0 :: mk_patch (pos + 1) typlbl 0 :: ps) rt1 ((pos + 3) :: sl)
      | Kswitch tbl_const tbl_block =>
          op SWITCH ;> Z.of_nat #|tbl_block| + 256 * Z.of_nat #|tbl_const| ;>
          let! '(pos1, ps1) := put_tableM tbl_const 0 (pos + 2) ps in
          let! '(pos2, ps2) := put_tableM tbl_block #|tbl_const| pos1 ps1 in
          emitM fuel c pos2 ds ps2 rt sl
      | Kpushfields n =>
          op PUSHFIELDS ;> Z.of_nat n ;> emitM fuel c (pos + 2) ds ps rt sl
      | Kfield n =>
          if (n <=? 1)%nat then op GETFIELD0 + Z.of_nat n ;> emitM fuel c (pos + 1) ds ps rt sl
          else op GETFIELD ;> Z.of_nat n ;> emitM fuel c (pos + 2) ds ps rt sl
      | Ksetfield n =>
          op SETFIELD ;> Z.of_nat n ;> emitM fuel c (pos + 2) ds ps rt sl
      | Kensurestackcapacity size =>
          op ENSURESTACKCAPACITY ;> Z.of_nat size ;> emitM fuel c (pos + 2) ds ps rt sl
      | Kproj n =>
          op PROJ ;> Z.of_nat n ;> emitM fuel c (pos + 2) ds ps rt sl
      | Kgetglobal kn =>
          let '(id, rt1) := rt_enter (Reloc_getglobal kn) rt in
            op GETGLOBAL ;> Z.of_nat id ;> emitM fuel c (pos + 2) ds ps rt1 ((pos + 1) :: sl)
      | Kprim o kn =>
          let '(id, rt1) := rt_enter (Reloc_getglobal kn) rt in
            op (opcode_of_prim_op o) ;> Z.of_nat id ;> emitM fuel c (pos + 2) ds ps rt1 ((pos + 1) :: sl)
      | Ksubstinstance u =>
          let '(id, rt1) := rt_enter (Reloc_const (Const_univ_instance u)) rt in
            op SUBSTINSTANCE ;> Z.of_nat id ;> emitM fuel c (pos + 2) ds ps rt1 ((pos + 1) :: sl)
      | Kbranch lbl =>
          op BRANCH ;> 0 ;> emitM fuel c (pos + 2) ds (mk_patch (pos + 1) lbl 0 :: ps) rt sl
      | Kcamlprim o lbl =>
          let '(id, rt1) := rt_enter (Reloc_caml_prim o) rt in
            op (opcode_of_arr_op o) ;> 0 ;> Z.of_nat id ;>
              emitM fuel c (pos + 3) ds (mk_patch (pos + 1) lbl 0 :: ps) rt1 ((pos + 2) :: sl)
      | Kmkparray =>
          op MAKEBLOCK1 ;> Z.of_nat 0 ;> emitM fuel c (pos + 2) ds ps rt sl
      | Kstop =>
          op STOP ;> emitM fuel c (pos + 1) ds ps rt sl
      end
  end
  end.

Fixpoint emit_segsM (segs : list bytecodes) (pos : Z) (ds : list ldef)
    (ps : list patch) (rt : rtable) (sl : list Z) : Writer.M Z mstate :=
  match segs with
  | [] => Writer.ret (pos, ds, ps, rt, sl)
  | seg :: segs =>
      let! '(pos, ds, ps, rt, sl) := emitM (2 * #|seg| + 1)%nat seg pos ds ps rt sl in
      emit_segsM segs pos ds ps rt sl
  end.

(** At least the number of words of an instruction (not proved, see
    above). *)
Definition size_instr (i : instruction) : nat :=
  match i with
  | Klabel _ => 0
  | Kpush | Krestart | Kstop | Kshort_apply _ => 1
  | Kappterm _ _ | Kclosure _ _ | Kmakeblock _ _ | Kcamlprim _ _ => 3
  | Kmakeswitchblock _ _ _ _ => 5
  | Kclosurerec _ _ lbl_types lbl_bodies | Kclosurecofix _ _ lbl_types lbl_bodies =>
      4 + (#|lbl_types| + #|lbl_bodies|)
  | Kswitch tbl_const tbl_block => 2 + (#|tbl_const| + #|tbl_block|)
  | _ => 2
  end.
(* in [Z]: with unary numbers, [Z.of_nat] on the size of a large code
   overflows the stack *)
Fixpoint size_seg (seg : bytecodes) (n : Z) : Z :=
  match seg with [] => n | i :: seg => size_seg seg (Z.of_nat (size_instr i) + n) end.
Fixpoint size_bound (segs : list bytecodes) (n : Z) : Z :=
  match segs with [] => n | seg :: segs => size_bound segs (size_seg seg n) end.

(** The index of the word at a position. *)
Definition word_index (p : Z) : PrimInt63.int := Uint63.of_Z p.

Fixpoint patch_words (lpos : label -> Z) (ps : list patch) (a : PArray.array Z) : PArray.array Z :=
  match ps with
  | [] => a
  | mk_patch q l back :: ps =>
      patch_words lpos ps (PArray.set a (word_index q) (lpos l - (q - back)))
  end.

(** [PArray.max_length], in [Z]. *)
Definition max_len : Z := 4194303.

(** The words: an array, or the list of [to_memory_one]. *)
Definition words_list (w : PArray.array Z + list Z) : list Z :=
  match w with inl a => elements a | inr l => l end.

Definition to_memory_wo (segments : list bytecodes)
    : (PArray.array Z + list Z) * list reloc_info * list Z :=
  let fallback := fun _ : unit =>
    let '(ws, relocs, slots) := to_memory_one segments in (inr ws, relocs, slots) in
  let n := size_bound segments 0 in
  if (0 <=? n) && (n <=? max_len) then
    let '((pos, ds, ps, rt, sl), a) :=
      Writer.run (word_index n) 0 (emit_segsM segments 0 [] [] rt_empty []) in
    let nl := max_defs ds 0 in
    if (pos <=? n) && (Z.of_nat nl <=? max_len) then
      let lab := fill_labels (rev_append ds []) (PArray.make (label_index nl) 0) in
      (inl (patch_words (find_label_arr nl lab) ps a), rev_append (rt_rev rt) [], rev_append sl [])
    else fallback tt
  else fallback tt.

(** ** The words pushed are the words consed *)

Definition split_words (st : estate) : mstate * list Z :=
  let '(pos, ws, ds, ps, rt, sl) := st in ((pos, ds, ps, rt, sl), ws).

(** [m] returns the first component of [r], and the words it writes, put on
    top of [ws], give the second one. *)
Definition tracks {S} (m : Writer.M Z S) (ws : list Z) (r : S * list Z) : Prop :=
  exists w, appends m (fst r) w /\ snd r = rev_append w ws.

Lemma tracks_ret {S} (s : S) ws : tracks (Writer.ret s) ws (s, ws).
Proof. by exists []; split=> //; exact: appends_ret. Qed.

Lemma tracks_push {S} x (m : Writer.M Z S) ws r : tracks m (x :: ws) r -> tracks (x ;> m) ws r.
Proof.
move=> [w [Hm Hr]]; exists (x :: w); split=> //.
exact: appends_bind (appends_push x) Hm.
Qed.

Lemma tracks_bind {S T} (m : Writer.M Z S) (f : S -> Writer.M Z T) ws s ws' r :
  tracks m ws (s, ws') -> tracks (f s) ws' r -> tracks (Writer.bind m f) ws r.
Proof.
move=> [w1 [Hm /= ->]] [w2 [Hf Hr]]; exists (w1 ++ w2); split; first exact: appends_bind Hm Hf.
by rw Hr !rev_append_rev rev_app_distr app_assoc.
Qed.

Lemma put_tableM_ok lbls k pos ws ps :
  let '(pos', ws', ps') := put_table lbls k pos ws ps in
  tracks (put_tableM lbls k pos ps) ws ((pos', ps'), ws').
Proof.
elim: lbls k pos ws ps => [|l lbls IH] k pos ws ps /=; first exact: tracks_ret.
move: (IH (S k) (pos + 1) (0 :: ws) (mk_patch pos l (Z.of_nat k) :: ps)).
by case: put_table => [[pos' ws'] ps'] H; exact: tracks_push.
Qed.

Lemma emitM_ok fuel insns pos ws ds ps rt sl :
  tracks (emitM fuel insns pos ds ps rt sl) ws (split_words (emit1 fuel insns pos ws ds ps rt sl)).
Proof.
elim: fuel insns pos ws ds ps rt sl => [|fuel IH] insns pos ws ds ps rt sl.
  by cbn [emit1 emitM split_words]; exact: tracks_ret.
case: insns => [|i c]; first by cbn [emit1 emitM split_words]; exact: tracks_ret.
(* as in [emit1_ok]: [emitM] is unfolded only when the first two
   instructions are split, or the kernel check is slow *)
case: i; intros; case: c => [|j c]; cbn [emit1 emitM].
all: repeat (match goal with |- context [match ?x with _ => _ end] =>
  lazymatch x with put_table _ _ _ _ _ => fail | rt_enter _ _ => fail | _ => destruct x end end).
all: try (case: rt_enter => id rt1).
all: repeat apply: tracks_push.
all: try exact: IH.
all: try (apply: (tracks_bind _ _ _ _ _ _ (tracks_ret _ _)); exact: IH).
all: match goal with |- context [put_table ?l ?k ?p ?w ?q] =>
  move: (put_tableM_ok l k p w q); case: put_table => [[p1 w1] q1] H1; apply: (tracks_bind _ _ _ _ _ _ H1) end.
all: match goal with |- context [put_table ?l ?k ?p ?w ?q] =>
  move: (put_tableM_ok l k p w q); case: put_table => [[p2 w2] q2] H2; apply: (tracks_bind _ _ _ _ _ _ H2) end.
all: exact: IH.
Qed.

Lemma emit_segsM_ok segs pos ws ds ps rt sl :
  tracks (emit_segsM segs pos ds ps rt sl) ws (split_words (emit_segs segs pos ws ds ps rt sl)).
Proof.
elim: segs pos ws ds ps rt sl => [|seg segs IH] pos ws ds ps rt sl; first exact: tracks_ret.
cbn [emit_segs emit_segsM]; move: (emitM_ok (2 * #|seg| + 1) seg pos ws ds ps rt sl).
case: emit1 => [[[[[pos' ws'] ds'] ps'] rt'] sl'] H.
exact: tracks_bind H (IH _ _ _ _ _ _).
Qed.

(** ** The patches *)

(** The positions of the patches decrease, from below [pos]. *)
Fixpoint decreasing (pos : Z) (ps : list patch) : Prop :=
  match ps with
  | [] => True
  | p :: ps => 0 <= p_pos p < pos /\ decreasing (p_pos p) ps
  end.

Lemma decreasing_le pos pos' ps : pos <= pos' -> decreasing pos ps -> decreasing pos' ps.
Proof. by case: ps => //= p ps H [Hp Hps]; split=> //; lia. Qed.

Lemma fold_estep_patches its pos ws ds ps rt sl :
  Z.of_nat #|ws| = pos -> decreasing pos ps ->
  let '(pos', ws', _, ps', _, _) := fold_left estep its (pos, ws, ds, ps, rt, sl) in
  Z.of_nat #|ws'| = pos' /\ decreasing pos' ps'.
Proof.
elim: its pos ws ds ps rt sl => [|it its IH] pos ws ds ps rt sl Hw Hps //.
have Hps' : decreasing (pos + 1) ps by apply: decreasing_le Hps; lia.
case: it => [w|l b|l|r|bm]; cbn [fold_left estep]; try case: rt_enter => id rt1.
all: apply: IH => //=; try lia.
by split=> //; lia.
Qed.

Fixpoint patch_list (lpos : label -> Z) (ps : list patch) (l : list Z) : list Z :=
  match ps with
  | [] => l
  | mk_patch q lbl back :: ps =>
      patch_list lpos ps (replace (Z.to_nat q) (lpos lbl - (q - back)) l)
  end.

Lemma patched_nil lpos ws p : patched lpos ws [] p = ws.
Proof. by elim: ws p => //= w ws IH p; rw IH. Qed.

Lemma patch_list_ok lpos ws ps pos tl : Z.of_nat #|ws| = pos -> decreasing pos ps ->
  patch_list lpos ps (rev ws ++ tl) = rev (patched lpos ws ps (pos - 1)) ++ tl.
Proof.
have R x (l : list Z) : rev (x :: l) = rev l ++ [x] by [].
elim: ws ps pos tl => [|w ws IH] [|[q l b] ps] pos tl Hw; rw ?patched_nil //.
  by case=> /= H _; cbn in Hw; lia.
move=> [/= Hq Hps]; cbn [length] in Hw; cbn [patched patch_list].
case: Z.eqb_spec => E; rw !R -!app_assoc /=.
- rw -IH; [by lia | by rw -E |].
  congr patch_list; rw /replace.
  have -> : Z.to_nat q = #|rev ws| by rw List.length_rev; lia.
  rw firstn_app Nat.sub_diag firstn_all firstn_O app_nil_r skipn_app skipn_all2; first by lia.
  by have -> : (S #|rev ws| - #|rev ws| = 1)%nat by lia.
- have H : decreasing (pos - 1) (mk_patch q l b :: ps) by split=> //=; lia.
  by apply: (IH _ _ (w :: tl) _ H); lia.
Qed.

Lemma patch_words_ok lpos ps a pos : pos <= Uint63.to_Z (PArray.length a) -> decreasing pos ps ->
  elements (patch_words lpos ps a) = patch_list lpos ps (elements a).
Proof.
elim: ps pos a => [|[q l b] ps IH] pos a Ha //= [Hq Hps].
have Hi : Uint63.to_Z (word_index q) = q.
  rw /word_index Uint63.of_Z_spec Z.mod_small //.
  by have := Uint63.to_Z_bounded (PArray.length a); lia.
set v := lpos l - (q - b).
have Ha' : q <= Uint63.to_Z (PArray.length (PArray.set a (word_index q) v)).
  by rw PArray.length_set; lia.
rw (IH q _ Ha' Hps); congr patch_list.
by rw elements_set ?Hi ?/nat_of ?Hi //; lia.
Qed.

(** ** Equality with [to_memory_one] *)

Lemma max_len_ok : Uint63.to_Z PArray.max_length = max_len.
Proof. by []. Qed.

Lemma room_index n : 0 <= n <= max_len -> Z.of_nat (room (word_index n)) = n.
Proof.
move=> H; have Hn : Uint63.to_Z (word_index n) = n.
  by rw /word_index Uint63.of_Z_spec Z.mod_small //; move: H; rw /max_len /Uint63.wB /=; lia.
have E : PrimInt63.leb (word_index n) PArray.max_length = true.
  by apply/Uint63.leb_spec; rw Hn max_len_ok; lia.
by rw /room E Cells.nat_ofK.
Qed.

Lemma length_elements {E} (a : PArray.array E) :
  Z.of_nat #|elements a| = Uint63.to_Z (PArray.length a).
Proof. by rw /elements /cells_upto length_map length_seq Cells.nat_ofK. Qed.

Theorem to_memory_wo_ok segments :
  let '(ws, relocs, slots) := to_memory_wo segments in
  (words_list ws, relocs, slots) = to_memory_one segments.
Proof.
rw /to_memory_wo; set n := size_bound segments 0.
case: ifP => [/andP [/Z.leb_le Hn0 /Z.leb_le Hn]|_]; last by case: to_memory_one => [[? ?] ?].
have := emit_segsM_ok segments 0 [] [] [] rt_empty [].
have := fold_estep_patches (concat (map emit_code segments)) 0 [] [] [] rt_empty [] erefl I.
rw -emit_segs_ok.
case E: emit_segs => [[[[[pos ws] ds] ps] rt] sl] [Hw Hps] [w [Hm /= Hr]].
have := run_appends (word_index n) 0 _ _ _ Hm.
case: Writer.run => st a /= [-> Ha].
case: ifP => [/andP [/Z.leb_le Hp Hl]|_]; last by case: to_memory_one => [[? ?] ?].
rw /to_memory_one E max_len_ok Hl /=; congr (_, _, _).
have Hw' : #|w| = #|ws| by rw Hr rev_append_rev app_nil_r List.length_rev.
have {}Ha : elements a = rev ws.
  rw Ha; first by have := room_index n (conj Hn0 Hn); lia.
  by rw Hr rev_append_rev app_nil_r rev_involutive.
rw (patch_words_ok _ _ _ pos) //; first by rw -length_elements Ha List.length_rev Hw; lia.
rw Ha; move: (find_label_arr _ _) => lpos.
rw finish_patched rev_append_rev -[X in patch_list _ _ X]app_nil_r.
exact: (patch_list_ok _ _ _ _ _ Hw Hps).
Qed.

(** The words and the relocations of the specification. *)
Corollary to_memory_wo_ok' segments :
  let '(ws, relocs, _) := to_memory_wo segments in (words_list ws, relocs) = to_memory segments.
Proof.
move: (to_memory_wo_ok segments) (to_memory_one_ok' segments).
by case: to_memory_wo => [[ws relocs] slots] <-.
Qed.
