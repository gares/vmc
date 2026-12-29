(** * The static checks of a program, by computation

    The precondition of the C loop ([Main.side_pre_co]) asks for two
    checks of the loaded code: the sizes of its words
    ([Boundary.prog_small]) and the stack capacity
    ([StackCheck.stack_ok]). [code_check] computes them
    ([code_check_ok]).

    [stack_ok] reads the code and its table in lists, from the head: about
    a minute on an image of twenty thousand words. The version below
    ([stack_ok_fast]) reads them in a [gmap] and takes less than three
    seconds. It is equal to the original ([stack_ok_fast_ok]). As in
    Load.v ([Load.entry_with]), the checks of one position are not written
    twice: [need_at_with] and [need_ok_with] are the originals, with the
    functions that read the code and the table as arguments. *)
From Stdlib Require Import ssreflect FunctionalExtensionality.
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import base gmap.
From VMC.Machine Require Import Opcodes Values Machine StackCheck CodeBound.
From VMC.Refine Require Import Boundary Load.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The words of the code *)

Definition prog_smallb (c : code) : bool :=
  forallb (fun w => (- 2 ^ 29 <=? w) && (w <? 2 ^ 29)) c.

Lemma prog_smallb_ok c : prog_smallb c = true -> prog_small c.
Proof.
move=> /forallb_forall H; apply/List.Forall_forall => w /H /andb_prop [/Z.leb_le ? /Z.ltb_lt ?]; lia.
Qed.

(** ** Reading the code and the tables in maps *)

Lemma fetch_in_eq c : fetch c = fetch_in (code_map c 0).
Proof. by apply: functional_extensionality => q; exact: fetch_in_ok. Qed.

Lemma fetch_labels_in_eq c : fetch_labels c = fetch_labels_in (code_map c 0).
Proof.
apply: functional_extensionality => org; apply: functional_extensionality => i.
by apply: functional_extensionality => n; exact: fetch_labels_in_ok.
Qed.

(** The table [T] of the positions [p], [p + 1], ... *)
Fixpoint tab_map {A} (T : list (option A)) (p : Z) : gmap Z A :=
  match T with
  | [] => ∅
  | Some x :: T => <[p := x]> (tab_map T (p + 1))
  | None :: T => tab_map T (p + 1)
  end.

Lemma tab_map_ok {A} (T : list (option A)) p q :
  tab_map T p !! q = if q <? p then None else nth (Z.to_nat (q - p)) T None.
Proof.
elim: T p => [|o T IH] p /=.
  by rw lookup_empty; case: Z.ltb => //; case: Z.to_nat.
have E : tab_map T (p + 1) !! q =
    if q <=? p then None else nth (Z.to_nat (q - p) - 1) T None.
  rw IH; case: Z.ltb_spec => H; case: Z.leb_spec => H' //; try lia.
  by have -> : Z.to_nat (q - (p + 1)) = (Z.to_nat (q - p) - 1)%nat by lia.
case: (Z.ltb_spec q p) => H.
  move: E; case: Z.leb_spec => [_ E|]; last lia.
  by case: o => [x|] //; rw lookup_insert_ne //; lia.
case: (Z.eq_dec q p) => [Eq|N].
  move: E; rw Eq Z.leb_refl Z.sub_diag => E.
  by case: o => [x|] //; rw lookup_insert_eq.
have -> : Z.to_nat (q - p) = S (Z.to_nat (q - p) - 1) by lia.
move: E; case: Z.leb_spec => [|_ E] /=; first lia.
by case: o => [x|] //; rw lookup_insert_ne //; lia.
Qed.

Definition tab_get {A} (M : gmap Z A) (q : Z) : option A := M !! q.

Lemma need_get T : need T = tab_get (tab_map T 0).
Proof. by apply: functional_extensionality => q; rw /need /tab_get tab_map_ok Z.sub_0_r. Qed.

(** A test on the [n] positions from [p]. *)
Fixpoint zall (f : Z -> bool) (n : nat) (p : Z) : bool :=
  match n with O => true | S n => if f p then zall f n (p + 1) else false end.

Lemma zall_ok f n k : zall f n (Z.of_nat k) = forallb (fun k => f (Z.of_nat k)) (seq k n).
Proof.
elim: n k => [|n IH] k; cbn [zall seq forallb]; first by [].
have -> : Z.of_nat k + 1 = Z.of_nat (S k) by lia.
by rw IH.
Qed.

(** ** [stack_ok] *)

Definition need_at_with : (Z -> option Z) -> (Z -> nat -> nat -> option (list Z)) -> Z ->
    (Z -> bool) -> (Z -> option needs) -> Z -> option needs :=
  ltac:(let t := eval cbv beta delta [need_at decode fetch_count sw_need] in (need_at (mkCode [] [])) in
        let t := eval pattern (fetch (mkCode [] [])), (fetch_labels (mkCode [] [])), (Z.of_nat (length (cwords (mkCode [] [])))),
          (is_lit (mkCode [] [])) in t in
        match t with ?f _ _ _ _ => exact f end).

Lemma need_at_with_ok c :
  need_at c = need_at_with (fetch c) (fetch_labels c) (Z.of_nat (length c)) (is_lit c).
Proof. reflexivity. Qed.

Definition need_ok_with : (Z -> option needs) -> (Z -> option Z) ->
    (Z -> nat -> nat -> option (list Z)) -> Z -> (Z -> bool) -> Z -> bool :=
  ltac:(let t := eval cbv beta delta
          [need_ok succ_le succ_le0 need_le entry_ok switch_ok decode fetch_count] in (need_ok (mkCode [] []) []) in
        let t := eval pattern (need []), (fetch (mkCode [] [])), (fetch_labels (mkCode [] [])),
          (Z.of_nat (length (cwords (mkCode [] [])))), (is_lit (mkCode [] [])) in t in
        match t with ?f _ _ _ _ _ => exact f end).

Lemma need_ok_with_ok c T :
  need_ok c T = need_ok_with (need T) (fetch c) (fetch_labels c) (Z.of_nat (length c)) (is_lit c).
Proof. reflexivity. Qed.

(** [StackCheck.sweep], with [M] the map of the table [acc] of the
    positions from [z] on, and [G] for [need_at c]. *)
Fixpoint sweep_in (G : (Z -> option needs) -> Z -> option needs) (prev : Z -> option needs)
    (k : nat) (z : Z) (acc : table) (M : gmap Z needs) : table :=
  match k with
  | O => acc
  | S k =>
      let p := z - 1 in
      let r := G (fun q => if p <? q then M !! q else prev q) p in
      sweep_in G prev k p (r :: acc) (if r is Some x then <[p := x]> M else M)
  end.

Lemma sweep_in_ok c prev k acc M :
  (forall q, M !! q = if q <? Z.of_nat k then None else nth (Z.to_nat (q - Z.of_nat k)) acc None) ->
  sweep_in (need_at c) (need prev) k (Z.of_nat k) acc M = sweep c prev k acc.
Proof.
elim: k acc M => [|k IH] acc M HM //; cbn [sweep_in sweep].
have -> : Z.of_nat (S k) - 1 = Z.of_nat k by lia.
have -> : (fun q => if Z.of_nat k <? q then M !! q else need prev q) =
    (fun q => if Z.of_nat k <? q then nth (Z.to_nat (q - Z.of_nat k - 1)) acc None else need prev q).
  apply: functional_extensionality => q; case: Z.ltb_spec => // Hq.
  rw HM; case: Z.ltb_spec => [|_]; first lia.
  by congr (nth _ acc None); lia.
set r := need_at c _ _; cbv zeta; apply: IH => q.
have Hr : (if r is Some x then <[Z.of_nat k := x]> M else M) !! q =
    if q =? Z.of_nat k then r else M !! q.
{ case: Z.eqb_spec => [->|N]; case: (r) => [x|] //.
  - by rw lookup_insert_eq.
  - by rw HM; case: Z.ltb_spec => //; lia.
  - by rw lookup_insert_ne //; lia. }
rw Hr HM; case: Z.eqb_spec => [->|N].
  by rw Z.ltb_irrefl Z.sub_diag.
case: Z.ltb_spec => H1; case: Z.ltb_spec => H2 //; try lia.
by have -> : Z.to_nat (q - Z.of_nat k) = S (Z.to_nat (q - Z.of_nat (S k))) by lia.
Qed.

Fixpoint sweeps_in (G : (Z -> option needs) -> Z -> option needs) (len : nat) (fuel : nat)
    (prev : table) : table :=
  match fuel with
  | O => prev
  | S fuel =>
      let P := tab_map prev 0 in
      let T := sweep_in G (tab_get P) len (Z.of_nat len) [] ∅ in
      if forallb (fun ab => eqb_needs ab.1 ab.2) (combine T prev) then T else sweeps_in G len fuel T
  end.

Lemma sweeps_in_ok c fuel prev : sweeps_in (need_at c) (length c) fuel prev = sweeps c fuel prev.
Proof.
elim: fuel prev => [|fuel IH] prev //; cbn [sweeps_in sweeps]; cbv zeta.
rw -need_get sweep_in_ok ?IH // => q.
by rw lookup_empty; case: Z.ltb => //; case: Z.to_nat.
Qed.

Definition stack_ok_fast (c : code) (gd : list value) : bool :=
  let W := code_map c 0 in
  let len := length c in
  let T := sweeps_in (need_at_with (fetch_in W) (fetch_labels_in W) (Z.of_nat len) (is_lit c)) len 8
             (repeat (Some (0, 0)%nat) len) in
  let R := tab_map T 0 in
  zall (need_ok_with (tab_get R) (fetch_in W) (fetch_labels_in W) (Z.of_nat len) (is_lit c)) (length T) 0 &&
  forallb (v_ok T) gd && entry_ok T 0.

Theorem stack_ok_fast_ok c gd : stack_ok_fast c gd = stack_ok c gd.
Proof.
rw /stack_ok_fast /stack_ok; cbv zeta.
rw -fetch_in_eq -fetch_labels_in_eq -need_at_with_ok sweeps_in_ok -/(need_table c) -need_get.
by rw -need_ok_with_ok (zall_ok _ _ 0) /table_ok.
Qed.

(** ** The two checks *)

Definition code_check (c : code) (gd : list value) : bool :=
  prog_smallb c && stack_ok_fast c gd.

Theorem code_check_ok c gd : code_check c gd = true -> prog_small c /\ stack_ok c gd = true.
Proof. by rw /code_check stack_ok_fast_ok => /andb_prop [/prog_smallb_ok H1 H2]. Qed.

(** ** The literal handles *)

(** The positions [clit c] of the literal handles of [c]: at each [p], a
    MAKEBLOCK1 0 (the handle), after a MAKEBLOCK2 0 at [p - 2] (the kind
    block), after a MAKEBLOCK1/2/3 0 or a MAKEBLOCK n 0 (the elements), and
    control enters the sequence at its first instruction only
    ([lit_entries_ok]): no label of the code, no code pointer of the global
    data and not the entry 0 points inside it ([lit_inner]). *)
Definition is_word (c : code) (q w : Z) : bool :=
  if fetch c q is Some w' then w' =? w else false.

Definition lit_at_ok (c : code) (p : Z) : bool :=
  let op o := Z.of_nat (opcode_number o) in
  is_word c p (op MAKEBLOCK1) && is_word c (p + 1) 0 &&
  is_word c (p - 2) (op MAKEBLOCK2) && is_word c (p - 1) 0 &&
  ((existsb (is_word c (p - 4)) [op MAKEBLOCK1; op MAKEBLOCK2; op MAKEBLOCK3] && is_word c (p - 3) 0) ||
   (is_word c (p - 5) (op MAKEBLOCK) && (if fetch c (p - 4) is Some n then 1 <=? n else false) &&
    is_word c (p - 3) 0)).

(** The first instruction of the sequence that ends at [p]: a MAKEBLOCK1/2/3
    at [p - 4] builds a fresh block too, so entering there is harmless. *)
Definition lit_start (c : code) (p : Z) : Z :=
  let op o := Z.of_nat (opcode_number o) in
  if existsb (is_word c (p - 4)) [op MAKEBLOCK1; op MAKEBLOCK2; op MAKEBLOCK3] && is_word c (p - 3) 0
  then p - 4 else p - 5.

Definition lit_inner (c : code) (q : Z) : bool :=
  existsb (λ p, (lit_start c p <? q) && (q <=? p)) (clit c).

(** The code positions that the instruction [i] at [q], which ends at
    [p'], names: those of [CodeBound.lcheck], and the return addresses it
    saves ([q] for PROJ, [p'] for APPLY1..4 and the checks of primitive
    integers, the next RESTART [p'] for GRABREC). *)
Definition instr_targets (c : code) (i : instr) (p' : Z) : list Z :=
  match i with
  | Iproj _ => [p' - 2]
  | Icheckint63 _ _ | Icheckint63g _ _ | Iapply_short _ => [p']
  | Ipush_retaddr ra => [ra]
  | Iclosure _ lbl | Ibranch lbl | Icamlcall _ lbl _ => [lbl]
  | Igrab _ => [p' - 3]
  | Igrabrec _ => [p' + 1; p' - 3; p']
  | Iswitch nc nb =>
      map (λ j, if fetch c (p' + Z.of_nat j) is Some ofs then p' + ofs else p') (seq 0 (Z.to_nat (nc + nb)))
  | Iclosurerec _ _ tl lbls | Iclosurecofix _ _ tl lbls => tl ++ lbls
  | Imakeswitchblock tl sl _ _ => [tl; sl]
  | _ => []
  end.

(** The targets of the instructions of [c] decoded one after the other from
    [q] (a jump table is skipped); [None] if the decoding stops before the
    end of the code. *)
Fixpoint code_targets (c : code) (fuel : nat) (q : Z) : option (list Z) :=
  if Z.of_nat (length c) <=? q then Some [] else
  match fuel with
  | O => None
  | S f =>
      match decode c (Cpos q) with
      | Some (i, p') =>
          let next := if i is Iswitch nc nb then p' + nc + nb else p' in
          if q <? next then
            if code_targets c f next is Some ts then Some (instr_targets c i p' ++ ts) else None
          else None
      | None => None
      end
  end.

(** The starts of the instructions decoded one after the other from [q],
    as [code_targets] walks them. *)
Fixpoint code_bounds (c : code) (fuel : nat) (q : Z) : option (list Z) :=
  if Z.of_nat (length c) <=? q then Some [] else
  match fuel with
  | O => None
  | S f =>
      match decode c (Cpos q) with
      | Some (i, p') =>
          let next := if i is Iswitch nc nb then p' + nc + nb else p' in
          if q <? next then
            if code_bounds c f next is Some bs then Some (q :: bs) else None
          else None
      | None => None
      end
  end.

Definition lit_bounds (c : code) : gset Z := list_to_set (default [] (code_bounds c (length c) 0)).

(** A position where control may enter: an instruction start of the
    sequential decoding, not inside a literal sequence. *)
Definition lit_good (c : code) (S : gset Z) (q : Z) : bool := bool_decide (q ∈ S) && negb (lit_inner c q).

Definition lit_goodB (c : code) (q : Z) : bool :=
  if clit c is [] then true else lit_good c (lit_bounds c) q.

(** The entry 0, the targets of the instructions and the code pointers of
    the global data are good, and every literal sequence starts at an
    instruction start. *)
Definition lit_entries_ok (c : code) (gd : list value) : bool :=
  let S := lit_bounds c in
  lit_good c S 0 &&
  (if code_targets c (length c) 0 is Some ts then forallb (lit_good c S) ts else false) &&
  forallb (vb (lit_good c S)) gd &&
  forallb (λ p, bool_decide (lit_start c p ∈ S)) (clit c).

Definition lit_check (c : code) (gd : list value) : bool :=
  forallb (lit_at_ok c) (clit c) && (if clit c is [] then true else lit_entries_ok c gd).

Lemma is_word_ok c q w : is_word c q w = true -> fetch c q = Some w.
Proof. by rw /is_word; case: fetch => // w' /Z.eqb_eq ->. Qed.

Lemma lit_check_ok c gd p : lit_check c gd = true -> is_lit c p = true ->
  fetch c p = Some (Z.of_nat (opcode_number MAKEBLOCK1)) /\ fetch c (p + 1) = Some 0 /\
  fetch c (p - 2) = Some (Z.of_nat (opcode_number MAKEBLOCK2)) /\ fetch c (p - 1) = Some 0.
Proof.
rw /lit_check /is_lit => /andb_prop [/forallb_forall H _] /existsb_exists [q [Hq /Z.eqb_eq ->]].
move: (H _ Hq); rw /lit_at_ok /=.
by move=> /andb_prop [/andb_prop [/andb_prop [/andb_prop [/is_word_ok -> /is_word_ok ->]
  /is_word_ok ->] /is_word_ok ->] _].
Qed.

(** ** The re-entries *)

Definition decode_with : (Z -> option Z) -> (Z -> nat -> nat -> option (list Z)) -> (Z -> bool) ->
    codeptr -> option (instr * Z) :=
  ltac:(let t := eval cbv beta delta [decode fetch_count] in (decode (mkCode [] [])) in
        let t := eval pattern (fetch (mkCode [] [])), (fetch_labels (mkCode [] [])), (is_lit (mkCode [] [])) in t in
        match t with ?f _ _ _ => exact f end).

Lemma decode_with_ok c : decode c = decode_with (fetch c) (fetch_labels c) (is_lit c).
Proof. reflexivity. Qed.

Definition entry_ok_with : (Z -> option needs) -> Z -> bool :=
  ltac:(let t := eval cbv beta delta [entry_ok need_le] in (entry_ok []) in
        let t := eval pattern (need []) in t in
        match t with ?f _ => exact f end).

Lemma entry_ok_with_ok T : entry_ok T = entry_ok_with (need T).
Proof. reflexivity. Qed.

Definition reentry_at (D : codeptr -> option (instr * Z)) (na : nat) (q : Z) : bool :=
  if D (Cpos q) is Some (Imakeaccu n, _) then Nat.ltb n na else false.

Definition need_table_fast (c : code) : table :=
  let W := code_map c 0 in
  let len := length c in
  sweeps_in (need_at_with (fetch_in W) (fetch_labels_in W) (Z.of_nat len) (is_lit c)) len 8
    (repeat (Some (0, 0)%nat) len).

Definition reentry_bounds (c : code) (bounds : list Z) : bool :=
  forallb (entry_ok_with (tab_get (tab_map (need_table_fast c) 0))) bounds.

Definition reentry_makeaccu (c : code) (frags : list Z) (na : nat) : bool :=
  let W := code_map c 0 in
  forallb (reentry_at (decode_with (fetch_in W) (fetch_labels_in W) (is_lit c)) na) frags.

(** The checks of the code for the re-entries of the conversion test:
    every boundary of [bounds] and every position of a MAKEACCU fragment
    of [frags] is an entry of the stack table, and every fragment of
    [frags] is a MAKEACCU that reads an entry below [na] of the atom
    table. *)
Definition reentry_check (c : code) (bounds frags : list Z) (na : nat) : bool :=
  reentry_bounds c (bounds ++ frags) && reentry_makeaccu c frags na.

Theorem reentry_check_ok c bounds frags na : reentry_check c bounds frags na = true ->
  makeaccu_ok c frags na = true /\
  forall q, with_frags (fun q => existsb (Z.eqb q) bounds) frags q = true ->
    entry_ok (need_table c) q = true.
Proof.
rw /reentry_check /reentry_bounds /reentry_makeaccu /need_table_fast; cbv zeta.
rw -fetch_in_eq -fetch_labels_in_eq -need_at_with_ok sweeps_in_ok -/(need_table c) -need_get.
rw -entry_ok_with_ok -decode_with_ok => /andb_prop [/forallb_forall Hb Hm].
split; first exact: Hm.
move=> q /orb_prop [|] /existsb_exists [x [Hx /Z.eqb_eq ->]]; apply: Hb; apply/in_app_iff; by [left|right].
Qed.

(** The code positions where the conversion test re-enters the machine
    are good. *)
Definition reentry_lit_check (c : code) (bounds frags : list Z) : bool :=
  forallb (lit_goodB c) (bounds ++ frags).

Theorem reentry_lit_check_ok c bounds frags : reentry_lit_check c bounds frags = true ->
  forall q, with_frags (fun q => existsb (Z.eqb q) bounds) frags q = true -> lit_goodB c q = true.
Proof.
rw /reentry_lit_check => /forallb_forall Hb q /orb_prop [|] /existsb_exists [x [Hx /Z.eqb_eq ->]];
  apply: Hb; apply/in_app_iff; by [left|right].
Qed.
