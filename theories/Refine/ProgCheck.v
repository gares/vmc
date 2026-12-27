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
    (Z -> option needs) -> Z -> option needs :=
  ltac:(let t := eval cbv beta delta [need_at decode fetch_count sw_need] in (need_at []) in
        let t := eval pattern (fetch []), (fetch_labels []), (Z.of_nat (length (@nil Z))) in t in
        match t with ?f _ _ _ => exact f end).

Lemma need_at_with_ok c :
  need_at c = need_at_with (fetch c) (fetch_labels c) (Z.of_nat (length c)).
Proof. reflexivity. Qed.

Definition need_ok_with : (Z -> option needs) -> (Z -> option Z) ->
    (Z -> nat -> nat -> option (list Z)) -> Z -> Z -> bool :=
  ltac:(let t := eval cbv beta delta
          [need_ok succ_le succ_le0 need_le entry_ok switch_ok decode fetch_count] in (need_ok [] []) in
        let t := eval pattern (need []), (fetch []), (fetch_labels []), (Z.of_nat (length (@nil Z))) in t in
        match t with ?f _ _ _ _ => exact f end).

Lemma need_ok_with_ok c T :
  need_ok c T = need_ok_with (need T) (fetch c) (fetch_labels c) (Z.of_nat (length c)).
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
  let T := sweeps_in (need_at_with (fetch_in W) (fetch_labels_in W) (Z.of_nat len)) len 8
             (repeat (Some (0, 0)%nat) len) in
  let R := tab_map T 0 in
  zall (need_ok_with (tab_get R) (fetch_in W) (fetch_labels_in W) (Z.of_nat len)) (length T) 0 &&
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

(** ** The re-entries *)

Definition decode_with : (Z -> option Z) -> (Z -> nat -> nat -> option (list Z)) ->
    codeptr -> option (instr * Z) :=
  ltac:(let t := eval cbv beta delta [decode fetch_count] in (decode []) in
        let t := eval pattern (fetch []), (fetch_labels []) in t in
        match t with ?f _ _ => exact f end).

Lemma decode_with_ok c : decode c = decode_with (fetch c) (fetch_labels c).
Proof. reflexivity. Qed.

Definition entry_ok_with : (Z -> option needs) -> Z -> bool :=
  ltac:(let t := eval cbv beta delta [entry_ok need_le] in (entry_ok []) in
        let t := eval pattern (need []) in t in
        match t with ?f _ => exact f end).

Lemma entry_ok_with_ok T : entry_ok T = entry_ok_with (need T).
Proof. reflexivity. Qed.

Definition reentry_at (D : codeptr -> option (instr * Z)) (E : Z -> bool) (na : nat) (q : Z) : bool :=
  if D (Cpos q) is Some (Imakeaccu n, _) then Nat.ltb n na && E q else true.

Definition need_table_fast (c : code) : table :=
  let W := code_map c 0 in
  let len := length c in
  sweeps_in (need_at_with (fetch_in W) (fetch_labels_in W) (Z.of_nat len)) len 8
    (repeat (Some (0, 0)%nat) len).

Definition reentry_bounds (c : code) (bounds : list Z) : bool :=
  forallb (entry_ok_with (tab_get (tab_map (need_table_fast c) 0))) bounds.

Definition reentry_makeaccu (c : code) (na : nat) : bool :=
  let W := code_map c 0 in
  let E := entry_ok_with (tab_get (tab_map (need_table_fast c) 0)) in
  zall (reentry_at (decode_with (fetch_in W) (fetch_labels_in W)) E na) (length c) 0.

(** The checks of the code for the re-entries of the conversion test:
    every boundary of [bounds] and every MAKEACCU position is an entry of
    the stack table, and every MAKEACCU reads an entry below [na] of the
    atom table. *)
Definition reentry_check (c : code) (bounds : list Z) (na : nat) : bool :=
  reentry_bounds c bounds && reentry_makeaccu c na.

Theorem reentry_check_ok c bounds na : reentry_check c bounds na = true ->
  makeaccu_ok c na = true /\
  forall q, with_makeaccu (fun q => existsb (Z.eqb q) bounds) c q = true ->
    entry_ok (need_table c) q = true.
Proof.
rw /reentry_check /reentry_bounds /reentry_makeaccu /need_table_fast; cbv zeta.
rw -fetch_in_eq -fetch_labels_in_eq -need_at_with_ok sweeps_in_ok -/(need_table c) -need_get.
rw -entry_ok_with_ok -decode_with_ok (zall_ok _ _ 0) => /andb_prop [/forallb_forall Hb /forallb_forall Hm].
split.
- apply/forallb_forall => k /Hm. rw /reentry_at. case: decode => [[[] ?]|] //= n /andb_prop [] //.
- move=> q /orb_prop [/existsb_exists [x [Hx /Z.eqb_eq ->]]|]; first exact: Hb.
  rw /is_makeaccu. case E: decode => [[[] ?]|] // _.
  have Hr := decode_range _ _ _ E.
  have := Hm (Z.to_nat q) ltac:(apply/in_seq; lia). rw Z2Nat.id; last lia.
  by rw /reentry_at E => /andb_prop [].
Qed.

(** The largest operand of the positions that decode as MAKEACCU. *)
Fixpoint zmax (f : Z -> nat) (n : nat) (p : Z) : nat :=
  match n with O => O | S n => Nat.max (f p) (zmax f n (p + 1)) end.

Lemma zmax_ge f n k0 k : In k (seq k0 n) -> (f (Z.of_nat k) <= zmax f n (Z.of_nat k0))%nat.
Proof.
elim: n k0 => [|n IH] k0 //= [<-|Hk]; first lia.
have := IH _ Hk. have -> : Z.of_nat k0 + 1 = Z.of_nat (S k0) by lia. lia.
Qed.

Definition makeaccu_max (c : code) : nat :=
  let W := code_map c 0 in
  zmax (fun q => if decode_with (fetch_in W) (fetch_labels_in W) (Cpos q) is Some (Imakeaccu n, _) then n else O)
    (length c) 0.

Lemma makeaccu_max_ok c : makeaccu_ok c (S (makeaccu_max c)) = true.
Proof.
set f := fun q => if decode c (Cpos q) is Some (Imakeaccu n, _) then n else O.
have -> : makeaccu_max c = zmax f (length c) 0.
  by rw /makeaccu_max -fetch_in_eq -fetch_labels_in_eq -decode_with_ok.
apply/forallb_forall => k /(zmax_ge f _ 0). change (Z.of_nat 0) with 0. rw /f.
case: decode => [[[] ?]|] //= n H. apply/Nat.ltb_lt. lia.
Qed.
