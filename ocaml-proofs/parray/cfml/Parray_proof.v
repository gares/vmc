(** Specifications and proofs of the persistent arrays of [Parray.ml]
    (an adapted copy of rocq/kernel/parray.ml), in CFML.

    A family is the set of handles that share one underlying array; it is
    described by [Fam S D d]: [S] is its set of handles, [D p] the list of
    elements denoted by the handle [p], [d] the default shared by the whole
    family. Each operation is specified against [lget], [lset], [lmake]
    below (the operations of theories/Spec/ArrOps.v with [Z] indices,
    related to them in ParrayArrOps.v); persistence is the conclusion that
    [D] is unchanged on the handles the family already had, and the frame
    rule for the other families. *)

Set Implicit Arguments.
From CFML Require Import WPLib Stdlib.
From CFML Require Import LibSepGroup.
From TLC Require Import LibListZ LibMap LibSet.
From EXAMPLES Require Import ParrayAcc.
From EXAMPLES Require Parray_ml.
Import Parray_ml (kind_, Updated).
Existing Instance WPHeader.Use_Enc_any.Enc_any | 99.
Notation Root := Parray_ml.Array.
Notation Arr := CFML.WPArray.Array.
Notation llength := LibListZ.length.

(** ** The logical operations, with indices in [Z] *)

Section Logical.
Context {A : Type} {IA : Inhab A}.
Implicit Types (l : list A) (d e : A) (n : int).

Definition lget l d n : A := If 0 <= n < length l then LibContainer.read l n else d.
Definition lset l n e : list A := If 0 <= n < length l then LibContainer.update l n e else l.
Definition ltrunc n : int := If 0 <= n < 4194303 then n else 4194303.
Definition lmake n d : list A := make (ltrunc n) d.

End Logical.

(** ** The representation invariant *)

(** The cells of the handles in [M]. *)
Notation Hcells := (Group (@Ref (kind_ _) _)).

Section Inv.
Context {A : Type} {EA : Enc A} {IA : Inhab A}.

Global Instance Inhab_kind : Inhab (kind_ A) := Inhab_of_val (Root null arbitrary).

Implicit Types (M : map loc (kind_ A)) (D : loc -> list A) (c : list A) (d : A).

Definition next M (p : loc) : option loc :=
  match M[p] with Updated _ _ q => Some q | Root _ _ => None end.

(** [r] is the root, the only handle that holds the underlying array [a],
    whose contents is [c]; every other handle [p] is a difference
    [Updated (i, v, q)] with its successor [q] in the family and
    [D p = LibContainer.update (D q) i v]; the graph of successors is acyclic. *)
Record Inv M (r a : loc) c d D : Prop := {
  inv_root_dom : r \indom M;
  inv_root : M[r] = Root a d;
  inv_root_val : D r = c;
  inv_node : forall p, p \indom M -> p <> r -> exists i v q,
    M[p] = Updated i v q /\ q \indom M /\ 0 <= i < length c /\ D p = LibContainer.update (D q) i v;
  inv_len : forall p, p \indom M -> length (D p) = length c;
  inv_acc : forall p, p \indom M -> Acc (succ_rel (next M)) p }.


Lemma indom_upd M x y (v : kind_ A) : (x \indom (M[y:=v])) = (x = y \/ x \indom M).
Proof. apply (@indom_update_eq _ _ Inhab_kind). Qed.

Lemma dom_upd M x (v : kind_ A) : x \indom M -> dom (M[x:=v]) = dom M.
Proof. intros Hx. exact (@dom_update_at_indom loc x (kind_ A) _ v M Hx). Qed.

Lemma inv_root_case M r a c d D t a0 d0 :
  Inv M r a c d D -> t \indom M -> M[t] = Root a0 d0 -> t = r /\ a0 = a /\ d0 = d.
Proof.
  introv HI Ht E. tests Etr: (t = r).
  { rewrite (inv_root HI) in E. inverts E. auto. }
  { forwards (i&v&q&E'&_): inv_node HI Ht Etr. rewrite E' in E. inverts E. }
Qed.

Lemma inv_updated_case M r a c d D t i v p :
  Inv M r a c d D -> t \indom M -> M[t] = Updated i v p ->
  t <> r /\ p \indom M /\ 0 <= i < length c /\ D t = LibContainer.update (D p) i v.
Proof.
  introv HI Ht E. asserts Etr: (t <> r).
  { intros ->. rewrite (inv_root HI) in E. inverts E. }
  forwards (i'&v'&q&E'&Hq&Hi&HD): inv_node HI Ht Etr. rewrite E' in E. inverts E. auto.
Qed.

(** The step shared by [rerootk] and [set]: the root [p] gives the array to
    [t], which becomes the root with contents [c2], and becomes the
    difference [Updated (i, v', t)]. [t] is either a handle of the family or
    a fresh one; [D2] agrees with [D] on the handles of the family. *)
Lemma inv_step M p a c d D D2 t i v' c2 :
  Inv M p a c d D -> t <> p ->
  (forall x, x \indom M -> D2 x = D x) -> D2 t = c2 ->
  0 <= i < length c -> length c2 = length c -> LibContainer.update c2 i v' = c ->
  Inv (M[t := Root a d][p := Updated i v' t]) t a c2 d D2.
Proof.
  introv HI Htp HD2 Ht2 Hi Hl Hu. lets Hp: inv_root_dom HI.
  asserts Rd: (forall x, x \indom (M[t := Root a d][p := Updated i v' t]) -> x = t \/ x \indom M).
  { intros x Hx. rewrite indom_upd in Hx. destruct Hx as [->|Hx]; [right; exact Hp|].
    rewrite indom_upd in Hx. destruct Hx as [->|Hx]; [left; reflexivity|right; exact Hx]. }
  asserts Rt: ((M[t := Root a d][p := Updated i v' t])[t] = Root a d).
  { rewrite read_update_neq; [|auto]. apply read_update_same. }
  asserts Rp: ((M[t := Root a d][p := Updated i v' t])[p] = Updated i v' t).
  { apply read_update_same. }
  asserts Rx: (forall x, x <> t -> x <> p ->
    (M[t := Root a d][p := Updated i v' t])[x] = M[x]).
  { intros x Hxt Hxp. rewrite read_update_neq; [|auto]. rewrite read_update_neq; auto. }
  constructor.
  { rewrite indom_upd. right. rewrite indom_upd. auto. }
  { exact Rt. }
  { exact Ht2. }
  { intros x Hx Hxt. tests Exp: (x = p).
    { exists i v' t. splits.
      { exact Rp. }
      { rewrite indom_upd. right. rewrite indom_upd. auto. }
      { rewrite Hl. exact Hi. }
      { rewrite (HD2 p Hp), Ht2, (inv_root_val HI). auto. } }
    { destruct (Rd x Hx) as [->|Hx']; [false|].
      forwards (j&w&q&E&Hq&Hj&HDx): inv_node HI Hx' Exp.
      exists j w q. splits.
      { rewrite (Rx x Hxt Exp). exact E. }
      { rewrite indom_upd. right. rewrite indom_upd. auto. }
      { rewrite Hl. exact Hj. }
      { rewrite (HD2 x Hx'), (HD2 q Hq). exact HDx. } } }
  { intros x Hx. destruct (Rd x Hx) as [->|Hx'].
    { rewrite Ht2. auto. }
    { rewrite (HD2 x Hx'), (inv_len HI Hx'). auto. } }
  { intros x Hx.
    asserts Nt: (next (M[t := Root a d][p := Updated i v' t]) t = None).
    { unfold next. rewrite Rt. auto. }
    destruct (Rd x Hx) as [->|Hx'].
    { apply acc_root; exact Nt. }
    apply (acc_flip (fun x y => classicT (x = y)) (next M) _ t p Nt).
    { unfold next. rewrite Rp. reflexivity. }
    { intros y Hyt Hyp. unfold next. rewrite (Rx y Hyt Hyp). reflexivity. }
    { applys inv_acc HI Hx'. } }
Qed.

Definition Fam (S : set loc) D d : hprop :=
  \exists M r a c, \[Inv M r a c d D /\ dom M = S] \* Hcells M \* a ~> Arr c.

End Inv.

(** ** [rerootk] and [reroot] *)

Import Parray_ml.
From CFML.Stdlib Require Import Array_proof.

Section Reroot.
Context {A : Type} {EA : Enc A} {IA : Inhab A}.
Implicit Types (M : map loc (kind_ A)) (D : loc -> list A) (c : list A) (d : A).

Lemma rerootk_spec : forall M r a c d D (t : loc) (k : func) B {EB : Enc B} (Q : B -> hprop),
  Inv M r a c d D -> t \indom M ->
  (forall M', Inv M' t a (D t) d D -> dom M' = dom M ->
     SPEC (k a) PRE (Hcells M' \* a ~> Arr (D t)) POST Q) ->
  SPEC (Parray_ml.rerootk t k)
    PRE (Hcells M \* a ~> Arr c)
    POST Q.
Proof.
  introv HI Ht Hk. pose proof (inv_acc HI Ht) as HA. gen k Q Hk.
  induction HA as [t HAt IH]; intros.
  eapply (@rerootk_cf__ B _ A _); xcf_post tt.
  xchange (@Group_rem _ t _ _ M (@Ref (kind_ A) _) Ht). xapp.
  xchange <- (@Group_rem _ t _ _ M (@Ref (kind_ A) _) Ht). xmatch.
  { destruct (inv_root_case HI Ht (eq_sym H0)) as (->&->&->).
    asserts HI': (Inv M r a (D r) d D). { rewrite (inv_root_val HI). exact HI. }
    rewrite <- (inv_root_val HI). xapp (Hk M HI' (eq_refl _)). xsimpl. }
  { destruct (inv_updated_case HI Ht (eq_sym H0)) as (Htr&Hp&Hi&HDt). unfold t_ in *.
    asserts Rpt: (succ_rel (next M) p t). { unfold succ_rel, next. rewrite <- H0. reflexivity. }
    asserts Htp: (t <> p). { exact (acc_no_self (next M) t p (Acc_intro t HAt) Rpt). }
    xlet_fun (fun (k' : func) => forall M', Inv M' p a (D p) d D -> dom M' = dom M ->
      SPEC (k' a) PRE (Hcells M' \* a ~> Arr (D p)) POST Q).
    { rename H into HI', H1 into Hdom.
      asserts Hp': (p \indom M'). { pose proof Hp as X. rewrite <- Hdom in X. exact X. }
      asserts Ht': (t \indom M'). { pose proof Ht as X. rewrite <- Hdom in X. exact X. }
      asserts Hix: (index (D p) i). { rewrite index_eq_inbound, (inv_len HI Hp). exact Hi. }
      asserts Ht'': (t \indom (M' \-- p)).
      { rewrite dom_remove_one. rew_set. auto. }
      xapp. { exact Hix. } xapp. { exact Hix. }
      xchange (@Group_rem _ p _ _ M' (@Ref (kind_ A) _) Hp').
      xchange (@Group_rem _ t _ _ (M' \-- p) (@Ref (kind_ A) _) Ht'').
      xapp. xapp. xapp.
      rewrite (inv_root HI').
      xchange (@Group_add_again _ t _ _ (M' \-- p) (@Ref (kind_ A) _) (Root a d) Ht'').
      rewrite (@update_remove_one_neq _ _ M' p t (Root a d) (fun E => Htp (eq_sym E))).
      asserts Hp'': (p \indom (M'[t := Root a d])). { rewrite indom_upd. auto. }
      xchange (@Group_add_again _ p _ _ (M'[t := Root a d]) (@Ref (kind_ A) _) (Updated i (D p)[i] t) Hp'').
      asserts HI2: (Inv (M'[t := Root a d][p := Updated i (D p)[i] t]) t a (D t) d D).
      { eapply (inv_step D ((D p)[i]) HI' Htp).
        { auto. }
        { reflexivity. }
        { rewrite (inv_len HI Hp). exact Hi. }
        { rewrite HDt. apply LibListZ.length_update. }
        { rewrite HDt, LibListZ.update_update_same; [|exact Hix]. apply LibListZ.update_same. exact Hix. } }
      asserts Hdom2: (dom (M'[t := Root a d][p := Updated i (D p)[i] t]) = dom M).
      { rewrite (dom_upd _ Hp''), (dom_upd _ Ht'). exact Hdom. }
      rewrite <- HDt. xapp (Hk _ HI2 Hdom2). xsimpl. }
    { xapp (IH p Rpt Hp k'__ Q Spec_k'__). xsimpl. } }
Qed.

Lemma reroot_spec : forall M r a c d D (t : loc),
  Inv M r a c d D -> t \indom M ->
  SPEC (Parray_ml.reroot t)
    PRE (Hcells M \* a ~> Arr c)
    POST (fun (a' : loc) => \exists M', \[a' = a /\ Inv M' t a (D t) d D /\ dom M' = dom M] \*
      Hcells M' \* a ~> Arr (D t)).
Proof.
  introv HI Ht. eapply (@reroot_cf__ A _); xcf_post tt.
  xlet_fun (fun (f : func) => forall (x : loc), SPEC (f x) PRE \[] POST (fun y => \[y = x])).
  { xval. xsimpl. reflexivity. }
  xapp (@rerootk_spec M r a c d D t f0__ loc _ (fun res__ : loc =>
        (\exists M', \[res__ = a /\ Inv M' t a (D t) d D /\ dom M' = dom M] \*
           Hcells M' \* a ~> Arr (D t)) \* \GC) HI Ht).
  { intros M' HI' Hd. xapp. xsimpl. auto. }
  intros x M' HM'. xsimpl M'. exact HM'.
Qed.

End Reroot.

(** ** The six operations *)

Lemma length_to_int_spec : forall (n : int),
  SPEC (Parray_ml.length_to_int n) PRE \[] POST (fun (m : int) => \[m = n]).
Proof. intros. eapply (@length_to_int_cf__ int _); xcf_post tt. xval. xsimpl. auto. Qed.

Hint Extern 1 (RegisterSpec Parray_ml.length_to_int) => Provide length_to_int_spec : core.

(** CFML's library states no specification of [Array.copy] (the one in
    lib/stdlib/Array_proof.v is commented out); it is assumed here, as
    CFML assumes those of the other primitive operations on arrays. *)
Parameter array_copy_spec : forall A `{EA : Enc A} (xs : list A) (t : loc),
  SPEC (Array_ml.copy t)
    INV (t ~> Arr xs)
    POST (fun (t' : loc) => t' ~> Arr xs).

Section Ops.
Context {A : Type} {EA : Enc A} {IA : Inhab A}.
Implicit Types (D : loc -> list A) (d e : A) (n : int).

Lemma get_spec : forall S D d (p : loc) n,
  p \in S ->
  SPEC (Parray_ml.get p n)
    PRE (Fam S D d)
    POST (fun (x : A) => \[x = lget (D p) d n] \* Fam S D d).
Proof.
  introv Hp. eapply (@get_cf__ A _); xcf_post tt.
  unfold Fam at 1. xpull. intros M r a c [HI HS].
  subst S. xapp (reroot_spec HI Hp). intros a' M' [-> [HI' Hd]].
  pose proof (inv_root_dom HI') as Hp'.
  xapp. xif; intros Hc; rew_bool_eq in Hc.
  { xapp. xapp. { rewrite index_eq_inbound. exact Hc. }
    unfold Fam. xsimpl (>> M' p a (D p)).
    { unfold lget. case_if; tryfalse; auto. }
    { split; auto. } }
  { xchange (@Group_rem _ p _ _ M' (@Ref (kind_ A) _) Hp'). xapp.
    xchange <- (@Group_rem _ p _ _ M' (@Ref (kind_ A) _) Hp').
    rewrite (inv_root HI'). xmatch.
    { xval. unfold Fam. xsimpl (>> M' p a (D p)).
      { unfold lget. case_if; tryfalse; auto. }
      { split; auto. } } }
Qed.

Lemma set_spec : forall S D d (p : loc) n e,
  p \in S ->
  SPEC (Parray_ml.set p n e)
    PRE (Fam S D d)
    POST (fun (t : loc) => \exists S' D', Fam S' D' d \*
      \[S \c S' /\ t \in S' /\ (forall q, q \in S -> D' q = D q) /\ D' t = lset (D p) n e]).
Proof.
  introv Hp. eapply (@set_cf__ A _); xcf_post tt.
  unfold Fam at 1. xpull. intros M r a c [HI HS].
  subst S. xapp (reroot_spec HI Hp). intros a' M' [-> [HI' Hd]].
  pose proof (inv_root_dom HI') as Hp'.
  xapp. xif; intros Hc; rew_bool_eq in Hc.
  { asserts Hix: (index (D p) n). { rewrite index_eq_inbound. exact Hc. }
    xapp. xapp. { exact Hix. } xapp. { exact Hix. }
    xchange (@Group_rem _ p _ _ M' (@Ref (kind_ A) _) Hp'). xapp.
    xchange <- (@Group_rem _ p _ _ M' (@Ref (kind_ A) _) Hp').
    rewrite (inv_root HI'). xapp. intros t.
    xchange (@Group_heapdata_single _ t _ _ M' (@Ref (kind_ A) _) (Root a d) _). intros Hft.
    asserts Htp: (t <> p). { intros ->. contradiction. }
    xchange (@Group_rem _ p _ _ M' (@Ref (kind_ A) _) Hp'). xapp.
    xchange (@Group_add _ t _ _ (M' \-- p) (@Ref (kind_ A) _) (Root a d) _).
    rewrite (@update_remove_one_neq _ _ M' p t (Root a d) (fun E => Htp (eq_sym E))).
    asserts Hp'': (p \indom (M'[t := Root a d])). { rewrite indom_upd. auto. }
    xchange (@Group_add_again _ p _ _ (M'[t := Root a d]) (@Ref (kind_ A) _) (Updated n (D p)[n] t) Hp'').
    set (D2 := fun x => If x = t then (D p)[n:=e] else D x).
    asserts HI2: (Inv (M'[t := Root a d][p := Updated n (D p)[n] t]) t a ((D p)[n:=e]) d D2).
    { eapply (inv_step D2 ((D p)[n]) HI' Htp).
      { intros x Hx. unfold D2. case_if; auto. subst. contradiction. }
      { unfold D2. case_if; auto. }
      { exact Hc. }
      { apply LibListZ.length_update. }
      { rewrite LibListZ.update_update_same; [|exact Hix]. apply LibListZ.update_same. exact Hix. } }
    asserts Hdom2: (dom (M'[t := Root a d][p := Updated n (D p)[n] t]) = dom M \u \{t}).
    { rewrite (dom_upd _ Hp''), dom_update, Hd. reflexivity. }
    xval. unfold Fam. xsimpl (>> (dom M \u \{t}) D2 (M'[t := Root a d][p := Updated n (D p)[n] t]) t a ((D p)[n:=e])).
    { split; assumption. }
    { splits.
      { apply incl_prove. intros x Hx. rewrite set_in_union_eq. left. exact Hx. }
      { rewrite set_in_union_eq. right. apply in_single_self. }
      { intros q Hq. unfold D2. case_if; auto. subst q. rewrite <- Hd in Hq. contradiction. }
      { unfold D2, lset. repeat case_if; tryfalse; auto. } } }
  { xval. unfold Fam. xsimpl (>> (dom M) D M' p a (D p)).
    { split; assumption. }
    { splits.
      { apply incl_prove. intros x Hx. exact Hx. }
      { exact Hp. }
      { intros q Hq. reflexivity. }
      { unfold lset. case_if; tryfalse; auto. } } }
Qed.

Lemma default_spec : forall S D d (p : loc),
  p \in S ->
  SPEC (Parray_ml.default p)
    PRE (Fam S D d)
    POST (fun (x : A) => \[x = d] \* Fam S D d).
Proof.
  introv Hp. eapply (@default_cf__ A _); xcf_post tt.
  unfold Fam at 1. xpull. intros M r a c [HI HS].
  subst S. xapp (reroot_spec HI Hp). intros a' M' [-> [HI' Hd]].
  pose proof (inv_root_dom HI') as Hp'. xmatch.
  xchange (@Group_rem _ p _ _ M' (@Ref (kind_ A) _) Hp'). xapp.
  xchange <- (@Group_rem _ p _ _ M' (@Ref (kind_ A) _) Hp').
  rewrite (inv_root HI'). xmatch. xval. unfold Fam. xsimpl (>> M' p a (D p)).
  { reflexivity. }
  { split; assumption. }
Qed.

Lemma length_int_spec : forall S D d (p : loc),
  p \in S ->
  SPEC (Parray_ml.length_int p)
    PRE (Fam S D d)
    POST (fun (m : int) => \[m = llength (D p)] \* Fam S D d).
Proof.
  introv Hp. eapply (@length_int_cf__ A _); xcf_post tt.
  unfold Fam at 1. xpull. intros M r a c [HI HS].
  subst S. xapp (reroot_spec HI Hp). intros a' M' [-> [HI' Hd]].
  xapp. unfold Fam. xsimpl (>> M' p a (D p)).
  { reflexivity. }
  { split; assumption. }
Qed.

Lemma length_spec : forall S D d (p : loc),
  p \in S ->
  SPEC (Parray_ml.length p)
    PRE (Fam S D d)
    POST (fun (m : int) => \[m = llength (D p)] \* Fam S D d).
Proof.
  introv Hp. eapply (@length_cf__ A _); xcf_post tt.
  xapp (@length_int_spec S D d p Hp). xsimpl. auto.
Qed.

Lemma inv_single (q a : loc) (c : list A) d :
  Inv (q \:= Root a d) q a c d (fun _ => c).
Proof.
  constructor.
  { rewrite dom_single. apply in_single_self. }
  { apply read_single. }
  { reflexivity. }
  { intros x Hx Hxq. rewrite dom_single in Hx. rewrite in_single_eq in Hx. contradiction. }
  { intros x Hx. reflexivity. }
  { intros x Hx. rewrite dom_single, in_single_eq in Hx. subst x.
    apply acc_root. unfold next. rewrite read_single. reflexivity. }
Qed.

Lemma copy_spec : forall S D d (p : loc),
  p \in S ->
  SPEC (Parray_ml.copy p)
    PRE (Fam S D d)
    POST (fun (q : loc) => Fam S D d \* Fam '{q} (fun _ => D p) d).
Proof.
  introv Hp. eapply (@copy_cf__ A _); xcf_post tt.
  unfold Fam at 1. xpull. intros M r a c [HI HS].
  subst S. xapp (reroot_spec HI Hp). intros a' M' [-> [HI' Hd]].
  pose proof (inv_root_dom HI') as Hp'. xmatch.
  xchange (@Group_rem _ p _ _ M' (@Ref (kind_ A) _) Hp'). xapp.
  xchange <- (@Group_rem _ p _ _ M' (@Ref (kind_ A) _) Hp').
  rewrite (inv_root HI'). xmatch. xapp (@array_copy_spec A _ (D p) a). intros a2. xapp. intros q.
  xchange (@Group_singleton _ _ (@Ref (kind_ A) _) q (Root a2 d)).
  unfold Fam. xsimpl (>> M' p a (D p) (q \:= Root a2 d) q a2 (D p)).
  { split; assumption. }
  { split; [apply inv_single|apply dom_single]. }
Qed.

Lemma trunc_size_spec : forall n,
  SPEC (Parray_ml.trunc_size n) PRE \[] POST (fun (m : int) => \[m = ltrunc n]).
Proof.
  intros. eapply trunc_size_cf__; xcf_post tt. rewrite max_array_length32_cf__.
  xif; intros Hc; rew_bool_eq in Hc.
  { xapp. xsimpl. unfold ltrunc. case_if; tryfalse; auto. }
  { xval. xsimpl. unfold ltrunc. case_if; tryfalse; auto. }
Qed.

Lemma make_int_spec : forall n d,
  0 <= n ->
  SPEC (Parray_ml.make_int n d)
    PRE \[]
    POST (fun (p : loc) => Fam '{p} (fun _ => LibListZ.make n d) d).
Proof.
  introv Hn. eapply (@make_int_cf__ A _); xcf_post tt.
  xapp. { exact Hn. } intros a l ->. xapp. intros p.
  xchange (@Group_singleton _ _ (@Ref (kind_ A) _) p (Root a d)).
  unfold Fam. xsimpl (>> (p \:= Root a d) p a (LibListZ.make n d)).
  split; [apply inv_single|apply dom_single].
Qed.

Lemma make_spec : forall n d,
  SPEC (Parray_ml.make n d)
    PRE \[]
    POST (fun (p : loc) => Fam '{p} (fun _ => lmake n d) d).
Proof.
  intros. eapply (@make_cf__ A _); xcf_post tt.
  xapp trunc_size_spec. xapp make_int_spec.
  { unfold ltrunc. case_if; math. }
  xsimpl.
Qed.

End Ops.
