(** * The check of a configuration of the Four Color Theorem, in one file

    [check_reducible cf001] is a program that the proof of the Four Color
    Theorem runs on the VM. This file has the definitions that it needs, and
    nothing else: no theorem about them. TopApplicable.v applies the main
    theorem to it. With this file the packages of the Four Color Theorem and
    of MathComp need not be installed.

    The definitions are copied without change:
    - the first part from MathComp 2.6.0 ([eqtype], [ssrnat], [seq];
      https://github.com/math-comp/math-comp), except the type of types with
      equality, written here without Hierarchy Builder, as that tool
      generates it;
    - the others from the Four Color Theorem 1.4.3, one part per file
      (https://github.com/coq-community/fourcolor).
    For both: (c) Copyright 2006-2018 Microsoft Corporation and Inria,
    distributed under the terms of CeCILL-B (LICENSE.CeCILL-B in this
    directory). This file is distributed under the same terms.

    The copy is the original program: compiled by [compile_program], as in
    TopApplicable.v, the two give the same image, word for word, and the same
    global data (checked in Rocq on 2026-12-20, with both packages
    installed). *)

From Corelib Require Import ssreflect ssrfun ssrbool.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* MathComp's notations for [+], [<=], ... replace those of Rocq's library. *)
Set Warnings "-notation-overridden,-notation-for-abbreviation".

(** ** MathComp *)

(** *** eqtype *)

Definition eq_axiom (T : Type) (e : rel T) := forall x y : T, reflect (x = y) (e x y).

Module hasDecEq.
Record axioms_ (T : Type) := Axioms_ {eq_op : rel T; eqP : eq_axiom eq_op}.
End hasDecEq.

Module Equality.
#[projections(primitive)]
Record axioms_ (T : Type) := Class {eqtype_hasDecEq_mixin : hasDecEq.axioms_ T}.
Record type := Pack {sort : Type; #[canonical=no] class : axioms_ sort}.
End Equality.

Notation eqType := Equality.type.
Coercion Equality.sort : Equality.type >-> Sortclass.

(* The field is read through the constant [eqtype_hasDecEq_mixin], as in
   MathComp; written directly, it would be a primitive projection. *)
Definition eq_op := Eval cbv beta in
  (fun mixin (s : eqType) => hasDecEq.eq_op (mixin s (Equality.class s)) : rel s)
    Equality.eqtype_hasDecEq_mixin.
Arguments eq_op {s}.

Notation "x == y" := (eq_op x y) (at level 70, no associativity) : bool_scope.

Notation xpred1 := (fun a1 x => x == a1).
Notation xpredU1 := (fun a1 (p : pred _) x => (x == a1) || p x).

Definition pred1 (T : eqType) (a1 : T) := SimplPred (xpred1 a1).

(** *** ssrnat *)

Notation "n .+1" := (S n) (at level 1, left associativity, format "n .+1") : nat_scope.
Notation "n .+2" := n.+1.+1 (at level 1, left associativity, format "n .+2") : nat_scope.
Notation "n .+3" := n.+2.+1 (at level 1, left associativity, format "n .+3") : nat_scope.
Notation "n .-1" := (Nat.pred n) (at level 1, left associativity, format "n .-1") : nat_scope.
Notation "n .-2" := n.-1.-1 (at level 1, left associativity, format "n .-2") : nat_scope.

Fixpoint eqn (m n : nat) {struct m} :=
  match m, n with
  | 0, 0 => true
  | m'.+1, n'.+1 => eqn m' n'
  | _, _ => false
  end.

Lemma eqnP : eq_axiom eqn.
Proof.
move=> n m; apply: (iffP idP) => [|<-]; last by elim: n.
by elim: n m => [|n IHn] [|m] //= /IHn->.
Qed.

Definition nat_hasDecEq := hasDecEq.Axioms_ eqnP.
Canonical nat_eqType := Equality.Pack (Equality.Class nat_hasDecEq).

Definition addn := Nat.add.
Definition subn := Nat.sub.
Notation "m + n" := (addn m n) : nat_scope.
Notation "m - n" := (subn m n) : nat_scope.

Definition leq (m n : nat) := m - n == 0.
Notation "m <= n" := (leq m n) : nat_scope.
Notation "m < n" := (m.+1 <= n) : nat_scope.
Notation "m < n <= p" := ((m < n) && (n <= p)) : nat_scope.

Definition iter (T : Type) (n : nat) (f : T -> T) (x : T) :=
  let fix loop m := if m is i.+1 then f (loop i) else x in loop n.

Definition iteri (T : Type) (n : nat) (f : nat -> T -> T) (x : T) :=
  let fix loop m := if m is i.+1 then f i (loop i) else x in loop n.

Coercion nat_of_bool (b : bool) := if b then 1 else 0.

(** *** seq *)

Notation seq := list.

Declare Scope seq_scope.
Delimit Scope seq_scope with SEQ.
Open Scope seq_scope.
Bind Scope seq_scope with list.
Arguments nil {T}%_type_scope : rename.
Arguments cons {T}%_type_scope x s%_SEQ : rename.
Infix "::" := cons : seq_scope.
Notation "[ :: ]" := nil (format "[ :: ]") : seq_scope.
Notation "[ :: x1 ]" := (x1 :: [::]) (format "[ ::  x1 ]") : seq_scope.
Notation "[ :: x & s ]" := (x :: s) (only parsing) : seq_scope.
Notation "[ :: x1 , x2 , .. , xn & s ]" := (x1 :: x2 :: .. (xn :: s) ..) (only parsing) : seq_scope.
Notation "[ :: x1 ; x2 ; .. ; xn ]" := (x1 :: x2 :: .. [:: xn] ..)
  (format "[ ::  x1 ;  x2 ;  .. ;  xn ]") : seq_scope.

Definition bitseq := seq bool.

Section Seq.
Variable T : Type.
Implicit Types (x : T) (s : seq T).

Fixpoint size s := if s is _ :: s' then (size s').+1 else 0.

Fixpoint cat s1 s2 := if s1 is x :: s1' then x :: s1' ++ s2 else s2
where "s1 ++ s2" := (cat s1 s2) : seq_scope.

Definition ncons n x := iter n (cons x).
Definition nseq n x := ncons n x [::].

Definition head (x0 : T) s := if s is x :: _ then x else x0.

Section SeqFind.
Variable a : pred T.

Fixpoint count s := if s is x :: s' then a x + count s' else 0.
Fixpoint has s := if s is x :: s' then a x || has s' else false.
Fixpoint all s := if s is x :: s' then a x && all s' else true.
End SeqFind.

Fixpoint drop n s {struct s} :=
  match s, n with
  | _ :: s', n'.+1 => drop n' s'
  | _, _ => s
  end.

Fixpoint take n s {struct s} :=
  match s, n with
  | x :: s', n'.+1 => x :: take n' s'
  | _, _ => [::]
  end.

Definition rot n s := drop n s ++ take n s.
Definition rotr n s := rot (size s - n) s.

Fixpoint catrev s1 s2 := if s1 is x :: s1' then catrev s1' (x :: s2) else s2.
Definition rev s := catrev s [::].

Fixpoint mask (m : bitseq) s {struct m} :=
  match m, s with
  | b :: m', x :: s' => if b then x :: mask m' s' else mask m' s'
  | _, _ => [::]
  end.
End Seq.

Infix "++" := cat : seq_scope.

Section EqSeq.
Variable T : eqType.

Fixpoint mem_seq (s : seq T) :=
  if s is y :: s' then xpredU1 y (mem_seq s') else xpred0.

Definition seq_eqclass := seq T.
Coercion pred_of_seq (s : seq_eqclass) : {pred T} := mem_seq s.

Canonical seq_predType := PredType (pred_of_seq : seq T -> pred T).
End EqSeq.

Definition map (T1 T2 : Type) (f : T1 -> T2) :=
  fix map (s : seq T1) := if s is x :: s' then f x :: map s' else [::].

Definition pairmap (T1 T2 : Type) (f : T1 -> T1 -> T2) :=
  fix pairmap x (s : seq T1) := if s is y :: s' then f x y :: pairmap y s' else [::].

Definition foldr (T R : Type) (f : T -> R -> R) (z0 : R) :=
  fix foldr (s : seq T) := if s is x :: s' then f x (foldr s') else z0.

Fixpoint iota (m n : nat) {struct n} := if n is n'.+1 then m :: iota m.+1 n' else [::].

Definition mkseq (T : Type) (f : nat -> T) n : seq T := map f (iota 0 n).

(** ** color.v *)

Inductive color : predArgType := Color0 | Color1 | Color2 | Color3.

Notation palette c0 c1 c2 c3 := (fun c =>
  match c with Color0 => c0 | Color1 => c1 | Color2 => c2 | Color3 => c3 end).

Definition addc : color -> color -> color :=
  palette id (palette Color1 Color0 Color3 Color2)
             (palette Color2 Color3 Color0 Color1)
             (palette Color3 Color2 Color1 Color0).

Notation "c1 '+c' c2" := (addc c1 c2) (at level 50).

Definition eqc (c c' : color) : bool :=
  if c +c c' is Color0 then true else false.

Lemma eqcP : eq_axiom eqc.
Proof. by move=> [] []; constructor. Qed.

Definition color_hasDecEq := hasDecEq.Axioms_ eqcP.
Canonical color_eqType := Equality.Pack (Equality.Class color_hasDecEq).

Inductive edge_perm : Set :=
  | Eperm123 : edge_perm
  | Eperm132 : edge_perm
  | Eperm213 : edge_perm
  | Eperm231 : edge_perm
  | Eperm312 : edge_perm
  | Eperm321 : edge_perm.

Definition permc g :=
  match g with
  | Eperm123 => fun c => c
  | Eperm132 => palette Color0 Color1 Color3 Color2
  | Eperm213 => palette Color0 Color2 Color1 Color3
  | Eperm231 => palette Color0 Color2 Color3 Color1
  | Eperm312 => palette Color0 Color3 Color1 Color2
  | Eperm321 => palette Color0 Color3 Color2 Color1
  end.
Coercion permc : edge_perm >-> Funclass.

Definition colseq : predArgType := seq color.

Definition edge_rot := palette Eperm123 Eperm123 Eperm312 Eperm231.

(** ** chromogram.v *)

Inductive bit_stack : Set :=
  | Bstack0
  | Bpush0 (bs : bit_stack)
  | Bpush1 (bs : bit_stack).

(** ** cfmap.v *)

Inductive cpstep : Set :=
  | CpR of nat
  | CpR'
  | CpY
  | CpH
  | CpU
  | CpK
  | CpA.

Definition cprog := seq cpstep.

Record config := ConfigRecord {
  cfsym : bool;
  cfcontract_ref : seq nat;
  cfprog : cprog
}.

Module ConfigSyntax.
Definition H := CpH.
Definition Y := CpY.
Coercion CpR : nat >-> cpstep.

Definition cons_cp : cpstep -> cprog -> cprog := cons.

Fixpoint parse_config sym cc (cp : cprog) {struct cp} : config :=
  if cp is CpR i :: cp' then parse_config sym (i :: cc) cp' else
  ConfigRecord sym (rev cc) cp.

Notation "'Config' * s1 .. sn" :=
  (parse_config true [::] (cons_cp s1 .. (cons_cp sn [::]) .. ))
  (at level 100, s1, sn at level 8, format "'Config' *  s1  ..  sn").

Notation "'Config' * s1 .. sn" :=
  (parse_config true [::] (cons_cp s1 .. (cons_cp sn [::]) .. ))
  (at level 100, s1, sn at level 8, format "'Config' *  s1  ..  sn").
End ConfigSyntax.

Definition sub2ifgt2 n := if n is n'.+3 then n'.+1 else n.

Fixpoint cprsize (cp : cprog) :=
  match cp with
  | [::] => 2
  | CpY :: cp' => (cprsize cp').+1
  | CpU :: cp' => (cprsize cp').+2
  | CpK :: cp' => (cprsize cp').-2.+1
  | CpA :: cp' => sub2ifgt2 (cprsize cp')
  | _ :: cp' => cprsize cp'
  end.

Definition cpksize : cprog -> nat :=
  count (fun s => if s is CpH then true else false).

Inductive cfmask := Cfmask of bitseq & bitseq.

Definition cfmask1 cp i :=
  Cfmask (nseq (cprsize cp) false) (mkseq (pred1 i) (cpksize cp)).

Fixpoint cpadj cm (cp : cprog) {struct cp} :=
  match cp, cm with
  | CpR n :: cp', Cfmask mr mk =>
      let: Cfmask mr' mk' := cpadj (Cfmask (rotr n mr) mk) cp' in
      Cfmask (rot n mr') mk'
  | CpY :: cp', Cfmask [:: b0, b1, b2 & mr] mk =>
    if cpadj (Cfmask [:: b0, b2 & mr] mk) cp' is Cfmask [:: a0, a2 & mr'] mk'
    then Cfmask [:: a0 || b1, b0 || b2, a2 || b1 & mr'] mk'
    else cm
  | CpH :: cp', Cfmask [:: b0, b1 & mr] (b1' :: mk) =>
    if cpadj (Cfmask [:: b0, b1' & mr] mk) cp' is Cfmask [:: a0, a1 & mr'] mk'
    then Cfmask [:: a0 || b1, [|| b0, b1' | head b0 mr]
                  & if mr' is a2 :: mr'' then (a2 || b1) :: mr'' else mr']
                ((a1 || b1) :: mk')
    else cm
  | [::], Cfmask [:: b0; b1] [::] => Cfmask [:: b1; b0] [::]
  | _, _ => cm
  end.

(** ** ctree.v *)

Inductive ctree :=
  | CtreeNode of ctree & ctree & ctree
  | CtreeLeaf of  ctree
  | CtreeEmpty.

Inductive ctree_pair := CtreePair of ctree & ctree.

Definition ctree_empty t := if t is CtreeEmpty then true else false.

Definition ctree_empty_node t :=
  match t with
  | CtreeNode CtreeEmpty CtreeEmpty CtreeEmpty => true
  | CtreeNode _ CtreeEmpty CtreeEmpty => false
  | CtreeNode _ _ CtreeEmpty => false
  | _ => false
  end.

Definition ctree_empty_pair := CtreePair CtreeEmpty CtreeEmpty.

Definition ctree_cons t1 t2 t3 :=
  let t := CtreeNode t1 t2 t3 in
  match t with
  | CtreeNode CtreeEmpty CtreeEmpty CtreeEmpty => t1
  | CtreeNode _ CtreeEmpty CtreeEmpty => t
  | CtreeNode _ _ CtreeEmpty => t
  | _ => t
  end.

Definition ctree_cons0 (_ : ctree) := CtreeEmpty.
Definition ctree_cons1 t := ctree_cons t CtreeEmpty CtreeEmpty.
Definition ctree_cons2 t := ctree_cons CtreeEmpty t CtreeEmpty.
Definition ctree_cons3 t := ctree_cons CtreeEmpty CtreeEmpty t.
Definition ctree_simple_leaf := CtreeLeaf CtreeEmpty.
Definition ctree_cons_e :=
  palette ctree_cons0 ctree_cons1 ctree_cons2 ctree_cons3.

Fixpoint ctree_union tl tr {struct tr} :=
  match tl, tr with
  | CtreeNode tl1 tl2 tl3, CtreeNode tr1 tr2 tr3 =>
    ctree_cons (ctree_union tl1 tr1) (ctree_union tl2 tr2) (ctree_union tl3 tr3)
  | CtreeEmpty, _ => tr
  | _, CtreeEmpty => tl
  | _, _          => ctree_simple_leaf
  end.

Fixpoint ctree_rotl t :=
  if t isn't CtreeNode t1 t2 t3 then t else
  ctree_cons (ctree_rotl t3) (ctree_rotl t1) (ctree_rotl t2).

Fixpoint ctree_rotr t :=
  if t isn't CtreeNode t1 t2 t3 then t else
  ctree_cons (ctree_rotr t2) (ctree_rotr t3) (ctree_rotr t1).

Definition ctree_cons_rot t := ctree_cons t (ctree_rotl t) (ctree_rotr t).

Fixpoint ctree_union_rotlr tl tr {struct tr} :=
  match tl, tr with
  | CtreeNode tl1 tl2 tl3, CtreeNode tr1 tr2 tr3 =>
      let cur := ctree_union_rotlr in
      ctree_cons (cur tl3 tr2) (cur tl1 tr3) (cur tl2 tr1)
  | CtreeLeaf _, CtreeLeaf _ =>
    ctree_simple_leaf
  | _, _ =>
    ctree_union (ctree_rotl tl) (ctree_rotr tr)
  end.

Definition ctree_rotlr t := ctree_union_rotlr t t.

Fixpoint ctree_disjoint tl tr {struct tr} :=
  match tl, tr with
  | CtreeLeaf _, CtreeLeaf _ => false
  | CtreeNode tl1 tl2 tl3, CtreeNode tr1 tr2 tr3 =>
      if ctree_disjoint tl1 tr1
      then if ctree_disjoint tl2 tr2 then ctree_disjoint tl3 tr3 else false
      else false
  | _, _ => true
  end.

(** ** cfcolor.v *)

Section Cpbranch2.
Variable h : color -> ctree -> ctree.

Fixpoint cfcbr2 (et : colseq) : ctree :=
  if et is e :: et' then h e (cfcbr2 et') else ctree_simple_leaf.
End Cpbranch2.

Definition ctree_cons_perm g :=
  let cte c := ctree_cons_e (g c) in
  palette (cte Color0) (cte Color1) (cte Color2) (cte Color3).

Section Cpbranch1.
Variable g : color -> color.

Fixpoint cfcbr1 (et : colseq) : ctree :=
  if et is e :: et' then match g e with
  | Color0 => CtreeEmpty
  | Color1 => ctree_cons1 (cfcbr1 et')
  | Color2 => ctree_cons2 (cfcbr2 (ctree_cons_perm g) et')
  | Color3 => ctree_cons2 (cfcbr2 (ctree_cons_perm (Eperm132 \o g)) et')
  end else ctree_simple_leaf.
End Cpbranch1.

Definition cpbranch (et : colseq) : ctree :=
  if et is [:: _,  e & et'] then
    if e == Color0 then CtreeEmpty else cfcbr1 (edge_rot e) et'
  else CtreeEmpty.

Definition cpcolor1 s (f : colseq -> ctree) (et : colseq) :=
  let f2 c et' := f [:: c, c & et'] in
  match s, et with
  | CpR n, _ =>
    f (rot n et)
  | CpR', _ =>
    if size et <= 1 then CtreeEmpty else f (rotr 1 et)
  | CpU, _ =>
    ctree_union (f2 Color1 et) (ctree_union (f2 Color2 et) (f2 Color3 et))
  | CpK, [:: e1, e2 & et'] =>
    if e1 == e2 then CtreeEmpty else f (e1 +c e2 :: et')
  | CpY, e1 :: et' =>
    let e2 := Eperm231 e1 in let e3 := Eperm312 e1 in
    ctree_union (f [:: e2, e3 & et']) (f [:: e3, e2 & et'])
  | CpH, [:: e1, e2 & et'] =>
    if e1 == e2 then ctree_union (f2 (Eperm231 e1) et') (f2 (Eperm312 e1) et')
    else f [:: e2, e1 & et']
  | CpA, [:: e1, e2 & et'] =>
    if e1 == e2 then f (if et' is [::] then et else et') else CtreeEmpty
  | _, _ => CtreeEmpty
  end.

Fixpoint cpcolor0 (cp : cprog) : ctree :=
  let cpcol := foldr cpcolor1 cpbranch in
  match cp with
  | CpR _ :: cp' => cpcolor0 cp'
  | CpY :: cp' => cpcol cp' [:: Color1; Color2; Color3]
  | CpU :: cp' =>
      ctree_union (cpcol cp' [:: Color1; Color1; Color2; Color2])
                  (cpcol cp' [:: Color1; Color1; Color1; Color1])
  | _ => cpcol cp [:: Color1; Color1]
  end.

Definition cpcolor (cp : cprog) := ctree_cons_rot (cpcolor0 (rev cp)).

(** ** initctree.v *)

Definition ctree_table := seq ctree_pair.

Section InitCtree.
Notation ctz := ctree_empty_pair (only parsing).

Fixpoint ctree_add_dyck m n :=
  if n is n'.+1 then iteri m.+1 (fun m' => ctree_add_dyck m'.+1 n') else
  CtreeLeaf.

Fixpoint ctree_leaf_table_from lf n h : ctree_table :=
  match h with
  | 0 => [::]
  | 1 => [:: CtreePair lf lf]
  | h'.+2 =>
      [:: CtreePair lf lf, CtreePair CtreeEmpty lf
        & ctree_leaf_table_from (ctree_add_dyck 2 n lf) n.+1 h']
  end.

Definition ctree_leaf_table h : ctree_table :=
  let leaf1 := CtreeLeaf CtreeEmpty in
  CtreePair CtreeEmpty leaf1 :: ctree_leaf_table_from leaf1 0 h.

Definition ctree_merge_pair tu tu' :=
  let: CtreePair t0 t1 := tu in let: CtreePair t2 t3 := tu' in
  CtreePair (ctree_cons t1 t2 t3) (ctree_cons t0 t3 t2).

Definition ctree_merge_table (tab : ctree_table) : ctree_table :=
  if tab is line :: tab' then pairmap ctree_merge_pair line tab' else tab.

Fixpoint ctree_prune_1 t :=
  if t is CtreeNode t1 t2 t3 then
    ctree_cons (ctree_prune_1 t1) t2 CtreeEmpty
  else t.

Fixpoint ctree_prune_2 t :=
  if t is CtreeNode t1 t2 t3 then
    ctree_cons CtreeEmpty (ctree_prune_2 t2) t3
  else t.

Fixpoint ctree_prune_3 t :=
  if t is CtreeNode t1 t2 t3 then
    ctree_cons t1 CtreeEmpty (ctree_prune_3 t3)
  else t.

Definition ctree_init_tree h :=
  if iter h.-1 ctree_merge_table (ctree_leaf_table h)
    is [:: CtreePair t0 t1, CtreePair t2 t3 & _]
  then ctree_cons (ctree_prune_1 t1) (ctree_prune_2 t2) (ctree_prune_3 t3)
  else CtreeEmpty.
End InitCtree.

(** ** gtree.v *)

Inductive gtree :=
  | GtreeNode of gtree & gtree & gtree & gtree
  | GtreeLeaf0
  | GtreeLeaf1
  | GtreeLeaf2
  | GtreeLeaf3
  | GtreeLeaf01
  | GtreeLeaf12
  | GtreeLeaf13
  | GtreeLeaf23
  | GtreeEmpty.

Definition gtree_empty t := if t is GtreeEmpty then true else false.

Definition gtree_empty_and t b :=
  match t, b with
  | _, false => false
  | GtreeEmpty, true => true
  | _, _ => false
  end.

Definition gtree_empty4 t :=
  if t is GtreeNode t0 t1 t2 t3 then
    gtree_empty_and t0 (gtree_empty_and t1 (gtree_empty_and t2
                                                            (gtree_empty t3)))
  else false.

Inductive gtree_pair := GtreePair of gtree & gtree.

Definition empty_gtree_pair := GtreePair GtreeEmpty GtreeEmpty.

Definition gtree_cons_pairs t pt0 pt1 pt2 pt3 :=
  let: GtreePair t'0 t''0 := pt0 in
  let: GtreePair t'1 t''1 := pt1 in
  let: GtreePair t'2 t''2 := pt2 in
  let: GtreePair t'3 t''3 := pt3 in
  let mkpair0 t' t'' :=
    if gtree_empty4 t' then GtreePair t'0 t else
    if gtree_empty4 t'' then GtreePair t t''0 else GtreePair t' t'' in
  mkpair0 (GtreeNode t'0 t'1 t'2 t'3) (GtreeNode t''0 t''1 t''2 t''3).

(** ** initgtree.v *)

Section InitialGtree.
Definition gtree_table := seq gtree_pair.

Definition init_gtree_h1 : gtree_table :=
  [:: GtreePair GtreeLeaf01 GtreeLeaf0;
      GtreePair GtreeLeaf13 GtreeLeaf12;
      GtreePair GtreeLeaf23 GtreeLeaf23].

Definition gtree_merge_pairs pt0 pt1 pt2 :=
  let: GtreePair t0 t0' := pt0 in
  let: GtreePair t1 t1' := pt1 in
  let: GtreePair t2 t3 := pt2 in
  GtreePair (GtreeNode t0 t1' t2 t3) (GtreeNode t0' t1 t3 t2).

Fixpoint gtree_merge_line pt0 pt1 pt2 (lpt : gtree_table) d {struct d} :=
  let rest :=
    match d, lpt return gtree_table with
    | 0, _ => [::]
    | d'.+1, [::] =>
      [:: gtree_merge_pairs empty_gtree_pair pt0 pt1;
          gtree_merge_pairs empty_gtree_pair empty_gtree_pair pt0]
    | d'.+1, pt :: lpt' => gtree_merge_line pt pt0 pt1 lpt' d'
    end in
  gtree_merge_pairs pt0 pt1 pt2 :: rest : gtree_table.

Fixpoint gtree_init_table d h' {struct h'} : gtree_table :=
  if h' is h''.+1 then
    let tab := gtree_init_table d.+1 h'' in
    if tab is [:: pt1, pt0 & lpt] then
      gtree_merge_line pt0 pt1 empty_gtree_pair lpt d
    else tab
  else init_gtree_h1.

Definition gtree_init_tree h :=
  match h, gtree_init_table 0 h.-1 with
  | _.+1, GtreePair t _ :: _ => t
  | _, _ => GtreeEmpty
  end.
End InitialGtree.

(** ** gtreerestrict.v *)

Section GtreeRestrict.
Inductive gtree_restriction :=
  GtrNil | GtrCons of bit_stack & ctree & gtree_restriction.

Section GtrSplit.
Variables (A : Set) (continue : forall r0 r1 r2 r3 : gtree_restriction, A).

Fixpoint gtr_split r0 r1 r2 r3 r :=
  match r with
  | GtrNil => continue r0 r1 r2 r3
  | GtrCons bs (CtreeNode t1 t2 t3) r' =>
      let r02 := GtrCons (Bpush0 bs) t2 r0 in
      let r03 := GtrCons (Bpush1 bs) t3 r0 in
      let r023 := GtrCons (Bpush0 bs) t2 r03 in
      let r1' := if t1 is CtreeEmpty then r1 else GtrCons bs t1 r1 in
      let r2' bs' t':= GtrCons bs' t' r2 in
      let r3' bs' t' := GtrCons bs' t' r3 in
      match t2, t3, bs with
      | CtreeEmpty, CtreeEmpty, _ => gtr_split r0 r1' r2 r3 r'
      | CtreeEmpty, _, Bstack0 => gtr_split r03 r1' r2 r3 r'
      | CtreeEmpty, _, Bpush0 bs' => gtr_split r03 r1' r2 (r3' bs' t3) r'
      | CtreeEmpty, _, Bpush1 bs' => gtr_split r03 r1' (r2' bs' t3) r3 r'
      | _, CtreeEmpty, Bstack0 => gtr_split r02 r1' r2 r3 r'
      | _, CtreeEmpty, Bpush0 bs' => gtr_split r02 r1' (r2' bs' t2) r3 r'
      | _, CtreeEmpty, Bpush1 bs' => gtr_split r02 r1' r2 (r3' bs' t2) r'
      | _, _, Bstack0 => gtr_split r023 r1' r2 r3 r'
      | _, _, Bpush0 bs' => gtr_split r023 r1' (r2' bs' t2) (r3' bs' t3) r'
      | _, _, Bpush1 bs' => gtr_split r023 r1' (r2' bs' t3) (r3' bs' t2) r'
      end
  | GtrCons _ _ r' => gtr_split r0 r1 r2 r3 r'
  end.
End GtrSplit.

Fixpoint gtr_match0 r :=
  match r with
  | GtrNil => false
  | GtrCons _ (CtreeNode _ (CtreeLeaf _) _) _ => true
  | GtrCons _ (CtreeNode _ _ (CtreeLeaf _)) _ => true
  | GtrCons _ _ r' => gtr_match0 r'
  end.

Fixpoint gtr_match1 r :=
  match r with
  | GtrNil => false
  | GtrCons _ (CtreeNode (CtreeLeaf _) _ _) _ => true
  | GtrCons _ _ r' => gtr_match1 r'
  end.

Fixpoint gtr_match2 r :=
  match r with
  | GtrNil => false
  | GtrCons (Bpush0 _) (CtreeNode _ (CtreeLeaf _) _) _ => true
  | GtrCons (Bpush1 _) (CtreeNode _ _ (CtreeLeaf _)) _ => true
  | GtrCons _ _ r' => gtr_match2 r'
  end.

Fixpoint gtr_match3 r :=
  match r with
  | GtrNil => false
  | GtrCons (Bpush0 _) (CtreeNode _ _ (CtreeLeaf _)) _ => true
  | GtrCons (Bpush1 _) (CtreeNode _ (CtreeLeaf _) _) _ => true
  | GtrCons _ _ r' => gtr_match3 r'
  end.

Definition gtp_0_e := GtreePair GtreeLeaf0 GtreeEmpty.
Definition gtp_1_e := GtreePair GtreeLeaf1 GtreeEmpty.
Definition gtp_2_e := GtreePair GtreeLeaf2 GtreeEmpty.
Definition gtp_3_e := GtreePair GtreeLeaf3 GtreeEmpty.
Definition gtp_01_e := GtreePair GtreeLeaf01 GtreeEmpty.
Definition gtp_12_e := GtreePair GtreeLeaf12 GtreeEmpty.
Definition gtp_13_e := GtreePair GtreeLeaf13 GtreeEmpty.
Definition gtp_23_e := GtreePair GtreeLeaf23 GtreeEmpty.
Definition gtp_e_0 := GtreePair GtreeEmpty GtreeLeaf0.
Definition gtp_e_1 := GtreePair GtreeEmpty GtreeLeaf1.
Definition gtp_e_2 := GtreePair GtreeEmpty GtreeLeaf2.
Definition gtp_e_3 := GtreePair GtreeEmpty GtreeLeaf3.
Definition gtp_e_01 := GtreePair GtreeEmpty GtreeLeaf01.
Definition gtp_e_12 := GtreePair GtreeEmpty GtreeLeaf12.
Definition gtp_e_13 := GtreePair GtreeEmpty GtreeLeaf13.
Definition gtp_e_23 := GtreePair GtreeEmpty GtreeLeaf23.
Definition gtp_0_1 := GtreePair GtreeLeaf0 GtreeLeaf1.
Definition gtp_1_0 := GtreePair GtreeLeaf1 GtreeLeaf0.
Definition gtp_1_2 := GtreePair GtreeLeaf1 GtreeLeaf2.
Definition gtp_2_1 := GtreePair GtreeLeaf2 GtreeLeaf1.
Definition gtp_1_3 := GtreePair GtreeLeaf1 GtreeLeaf3.
Definition gtp_3_1 := GtreePair GtreeLeaf3 GtreeLeaf1.
Definition gtp_2_3 := GtreePair GtreeLeaf2 GtreeLeaf3.
Definition gtp_3_2 := GtreePair GtreeLeaf3 GtreeLeaf2.

Fixpoint gtree_restrict t r {struct t} :=
  match r, t with
  | GtrNil, _ => GtreePair GtreeEmpty t
  | _, GtreeNode t0 t1 t2 t3 =>
    let cont r0 r1 r2 r3 :=
      gtree_cons_pairs t (gtree_restrict t0 r0) (gtree_restrict t1 r1)
                         (gtree_restrict t2 r2) (gtree_restrict t3 r3) in
    gtr_split cont GtrNil GtrNil GtrNil GtrNil r
  | _, GtreeLeaf0 => if gtr_match0 r then gtp_0_e else gtp_e_0
  | _, GtreeLeaf1 => if gtr_match1 r then gtp_1_e else gtp_e_1
  | _, GtreeLeaf2 => if gtr_match2 r then gtp_2_e else gtp_e_2
  | _, GtreeLeaf3 => if gtr_match3 r then gtp_3_e else gtp_e_3
  | _, GtreeLeaf01 =>
    if gtr_match0 r
    then if gtr_match1 r then gtp_01_e else gtp_0_1
    else if gtr_match1 r then gtp_1_0 else gtp_e_01
  | _, GtreeLeaf12 =>
    if gtr_match1 r
    then if gtr_match2 r then gtp_12_e else gtp_1_2
    else if gtr_match2 r then gtp_2_1 else gtp_e_12
  | _, GtreeLeaf13 =>
    if gtr_match1 r
    then if gtr_match3 r then gtp_13_e else gtp_1_3
    else if gtr_match3 r then gtp_3_1 else gtp_e_13
  | _, GtreeLeaf23 =>
    if gtr_match2 r
    then if gtr_match3 r then gtp_23_e else gtp_2_3
    else if gtr_match3 r then gtp_3_2 else gtp_e_23
  | _, GtreeEmpty => empty_gtree_pair
  end.
End GtreeRestrict.

(** ** ctreerestrict.v *)

Section CtreeRestriction.
Inductive ctree_restriction :=
  CtrNil | CtrCons of bit_stack & gtree & ctree_restriction.

Section CtrSplit.
Variables (A : Set) (continue : forall r1 r2 r3 : ctree_restriction, A).

Fixpoint ctr_split r1 r2 r3 r {struct r} : A :=
  match r with
  | CtrNil => continue r1 r2 r3
  | CtrCons bs (GtreeNode t0 t1 t2 t3) r' =>
      let addr bs t r' := if t is GtreeEmpty then r' else CtrCons bs t r' in
      let dorec r2' r3' :=
        if t0 is GtreeEmpty then ctr_split (addr bs t1 r1) r2' r3' r' else
        let r2'' := CtrCons (Bpush0 bs) t0 r2' in
        let r3'' := CtrCons (Bpush1 bs) t0 r3' in
        ctr_split (addr bs t1 r1) r2'' r3'' r' in
      match bs with
      | Bstack0 => dorec r2 r3
      | Bpush0 bs' => dorec (addr bs' t2 r2) (addr bs' t3 r3)
      | Bpush1 bs' => dorec (addr bs' t3 r2) (addr bs' t2 r3)
      end
  | CtrCons _ _ r' => ctr_split r1 r2 r3 r'
  end.
End CtrSplit.

Section CtrDecr.
Variables (A : Set) (cont : forall lf1 lf2 lf3 : ctree, A).

Definition ctr_decr := Eval lazy beta zeta in
  let dlf lf klf := if lf is CtreeLeaf lf' then klf lf' else klf lf in
  let dlf1 lfk lf1 lf2 lf3 := dlf lf1 (fun lf1' => lfk lf1' lf2 lf3) in
  let dlf2 lfk lf1 lf2 lf3 := dlf lf2 (fun lf2' => lfk lf1 lf2' lf3) in
  let dlf3 lfk lf1 lf2 lf3 := dlf lf3 (fun lf3' => lfk lf1 lf2 lf3') in
  fix ctr_decr (lf1 lf2 lf3 : ctree) (r : ctree_restriction) {struct r} : A :=
  match r with
  | CtrNil => cont lf1 lf2 lf3
  | CtrCons bs t r' =>
    let lfk lf1' lf2' lf3' := ctr_decr lf1' lf2' lf3' r' in
    match t, bs with
    | GtreeLeaf0,  _        => dlf2 (dlf3 lfk) lf1 lf2 lf3
    | GtreeLeaf1,  _        => dlf1 lfk lf1 lf2 lf3
    | GtreeLeaf2,  Bpush0 _ => dlf2 lfk lf1 lf2 lf3
    | GtreeLeaf2,  Bpush1 _ => dlf3 lfk lf1 lf2 lf3
    | GtreeLeaf3,  Bpush0 _ => dlf3 lfk lf1 lf2 lf3
    | GtreeLeaf3,  Bpush1 _ => dlf2 lfk lf1 lf2 lf3
    | GtreeLeaf01, _        => dlf1 (dlf2 (dlf3 lfk)) lf1 lf2 lf3
    | GtreeLeaf12, Bstack0  => dlf1 lfk lf1 lf2 lf3
    | GtreeLeaf12, Bpush0 _ => dlf1 (dlf2 lfk) lf1 lf2 lf3
    | GtreeLeaf12, Bpush1 _ => dlf1 (dlf3 lfk) lf1 lf2 lf3
    | GtreeLeaf13, Bstack0  => dlf1 lfk lf1 lf2 lf3
    | GtreeLeaf13, Bpush0 _ => dlf1 (dlf3 lfk) lf1 lf2 lf3
    | GtreeLeaf13, Bpush1 _ => dlf1 (dlf2 lfk) lf1 lf2 lf3
    | GtreeLeaf23, Bpush0 _ => dlf2 (dlf3 lfk) lf1 lf2 lf3
    | GtreeLeaf23, Bpush1 _ => dlf2 (dlf3 lfk) lf1 lf2 lf3
    | _,           _        => lfk lf1 lf2 lf3
    end
  end.
End CtrDecr.

Definition ctree_cons_pairs pt1 pt2 pt3 :=
  let: CtreePair t1 t1' := pt1 in
  let: CtreePair t2 t2' := pt2 in
  let: CtreePair t3 t3' := pt3 in
  let t := CtreeNode t1 t2 t3 in let t' := CtreeNode t1' t2' t3' in
  match ctree_empty_node t, ctree_empty_node t' with
  | true, true => CtreePair CtreeEmpty CtreeEmpty
  | true, false => CtreePair CtreeEmpty t'
  | false, true => CtreePair t CtreeEmpty
  | false, false => CtreePair t t'
  end.

Definition ctree_leaf_pair lf1 lf2 lf3 lf1' lf2' lf3' :=
  let lf' := CtreeNode lf1' lf2' lf3' in
  match lf' with
  | CtreeNode CtreeEmpty CtreeEmpty CtreeEmpty =>
    CtreePair lf1' (ctree_cons lf1 lf2 lf3)
  | CtreeNode CtreeEmpty CtreeEmpty _ =>
    CtreePair lf' (ctree_cons lf1 lf2 lf1')
  | CtreeNode CtreeEmpty _ CtreeEmpty =>
    CtreePair lf' (ctree_cons lf1 lf1' lf3)
  | CtreeNode CtreeEmpty _ _ =>
    CtreePair lf' (ctree_cons lf1 lf1' lf1')
  | CtreeNode _ CtreeEmpty CtreeEmpty =>
    CtreePair lf' (ctree_cons lf2' lf2 lf3)
  | CtreeNode _ CtreeEmpty _ =>
    CtreePair lf' (ctree_cons lf2' lf2 lf2')
  | CtreeNode _ _ CtreeEmpty =>
    CtreePair lf' (ctree_cons lf3' lf3' lf3)
  | _ =>
    CtreePair lf' CtreeEmpty
  end.

Fixpoint ctree_restrict (h : nat) (t : ctree) r {struct h} :=
  match r, h, t with
  | CtrNil, _, _ => CtreePair t CtreeEmpty
  | _, h'.+1, CtreeNode t1 t2 t3 =>
    let rh' := ctree_restrict h' in
    let rk r1 r2 r3 := ctree_cons_pairs (rh' t1 r1) (rh' t2 r2) (rh' t3 r3) in
    ctr_split rk CtrNil CtrNil CtrNil r
  | _, 0, CtreeNode lf1 lf2 lf3 =>
    ctr_decr (ctree_leaf_pair lf1 lf2 lf3) lf1 lf2 lf3 r
  | _, _, _ =>
    ctree_empty_pair
  end.
End CtreeRestriction.

(** ** kempetree.v *)

Section KempeTreeClosure.
Variable h : nat.

Let ktc_fun := ctree -> ctree -> gtree -> ctree * gtree_pair.

Definition ktc_step closure kr :=
  let: (ctu, gtp) := kr in
  if ctree_empty ctu then kr else
  let: GtreePair gtr gtu := gtp in
  if gtree_empty gtr then kr else
  if gtree_empty gtu then (CtreeEmpty, empty_gtree_pair) else
  let: CtreePair ctu' ctr :=
    ctree_restrict h ctu (CtrCons Bstack0 gtr CtrNil) in
  closure ctu' (ctree_rotlr ctr) gtu.

Definition ktc_step2c step (closure : ktc_fun) ctu ctr gtu :=
  step (step (closure ctu ctr gtu)).

Definition ktc_dostep2c closure := ktc_step2c (ktc_step closure) closure.

Fixpoint Kempe_tree_closure d : ktc_fun :=
  if d is d'.+1 then ktc_dostep2c (Kempe_tree_closure d') else
  fun ctu ctr gtu => (ctu, gtree_restrict gtu (GtrCons Bstack0 ctr GtrNil)).
End KempeTreeClosure.

Definition Kempe_tree (cp : cprog) : ctree :=
  if cprsize cp is h.+2 then
    let ctu := ctree_init_tree h.+1 in
    let gtu := gtree_init_tree h.+1 in
    let ctr := cpcolor cp in
    fst (Kempe_tree_closure h h.+2 ctu ctr gtu)
  else CtreeEmpty.

(** ** cfcontract.v *)

Section ConfigContract.
Fixpoint ctrmsize (cp : cprog) : nat :=
  match cp with
  | CpR _ :: cp' => ctrmsize cp'
  | [:: CpY] => 0
  | CpY :: cp' => (ctrmsize cp').+1
  | CpH :: cp' => (ctrmsize cp').+3
  | _ => 0
  end.

Fixpoint ctrmask_rec (cci : seq nat) i n {struct n} : bitseq :=
  if n is n'.+1 then (i \in cci) :: ctrmask_rec cci i.+1 n' else [::].

Definition ctrmask cp cci := ctrmask_rec cci 0 (ctrmsize cp).

Let nsp (b : bool) := if b then orb else andb.

Fixpoint cfctr (mr mc : bitseq) (cp : cprog) {struct cp} : option cprog :=
  match cp, mr, mc with
  | CpR i :: cp', _, _ =>
    let mr' := rotr i mr in
    if cfctr mr' mc cp' is Some cpc then
      Some (CpR (count negb (take i mr')) :: cpc)
    else None
  | [:: CpY], [:: b1, b2, b3 & _], _ =>
    if nsp b1 b2 b3 then None else
    Some (if b1 || (b2 || b3) then [::] else [:: CpY])
  | CpY :: cp', [:: b1, b2 & mr'], b3 :: mc' =>
    if nsp b1 b2 b3 then None else
    if cfctr (b3 :: mr') mc' cp' is Some cpc then
      Some (if b1 || b2 then cpc else (if b3 then CpU else CpY) :: cpc)
    else None
  | CpH :: cp', [:: b1, b2 & mr'], [:: b3, b4, b5 & mc'] =>
    if nsp b3 b1 b4 || nsp b3 b2 b5 then None else
    if [&& b1, b2 & all id mr'] then None else
    if cfctr [:: b4, b5 & mr'] mc' cp' is Some cpc then
      Some (if b3 then cpc else
            if b1 then
               if b2 then CpA :: cpc else
               if b5 then cpc else CpK :: cpc
             else
               if b2 then (if b4 then cpc else CpK :: cpc) else
               if b4 then (if b5 then CpU :: cpc else CpY :: cpc) else
               if b5 then CpY :: cpc else CpH :: cpc)
     else None
  | _, _, _ => None
  end.

Fixpoint ctrband (cm : bitseq) (cp : cprog) {struct cp} : cfmask :=
  match cp, cm with
  | CpR n :: cp', _ =>
    let: Cfmask mr mk := ctrband cm cp' in Cfmask (rot n mr) mk
  | [:: CpY], _ =>
    Cfmask (nseq 3 false) [::]
  | CpY :: cp', b1 :: cm' =>
    if ctrband cm' cp' is Cfmask [:: a0, a1 & mr] mk then
      Cfmask [:: b1 || a0, false, b1 || a1 & mr] mk
    else Cfmask [::] [::]
  | CpH :: cp', [:: b1, b0, b2 & cm'] =>
    if ctrband cm' cp' is Cfmask [:: a0, a1, a2 & mr] mk then
      Cfmask [:: b0 || a0, b1, b2 || a2 & mr] ([|| b0, b1, b2 | a1] :: mk)
    else Cfmask [::] [::]
  | _, _ => Cfmask [::] [::]
  end.

Definition cfcontract_mask cf := ctrmask (cfprog cf) (cfcontract_ref cf).

Fixpoint cptriad ccm cp i :=
  if i is i'.+1 then
    let: Cfmask mrt mkt := cpadj (cfmask1 cp i') cp in
    let: Cfmask mrc mkc := ccm in
    let mct := mask mrc mrt ++ mask mkc mkt in
    if has negb mct && (2 < count id mct) then true else cptriad ccm cp i'
  else false.

Definition valid_ctrm (cm : bitseq) cp :=
  let n := count id cm in
  if n == 4 then cptriad (ctrband cm cp) cp (cpksize cp) else 0 < n <= 3.

Definition contract_ctree cf :=
  let cp := cfprog cf in let cm := cfcontract_mask cf in
  if cfctr (nseq (cprsize cp) false) cm cp is Some cpc then
    if valid_ctrm cm cp then Some (cpcolor cpc) else None
  else None.
End ConfigContract.

(** ** cfreducible.v *)

Section CfReducible.
Variable cf : config.

Definition check_reducible :=
  oapp (ctree_disjoint (Kempe_tree (cfprog cf))) false (contract_ctree cf).
End CfReducible.

(** ** configurations.v *)

Import ConfigSyntax.

Definition cf001 := Config* 13
  H 3 H 5 H 5 Y 4 H 4 Y 2 Y 1 Y.
