(** Acyclicity of the version graph of persistent arrays under rerooting.

    A store gives each handle its successor ([Updated (_, _, q)] has
    successor [q], [Array _] has none); the graph is acyclic when every
    handle is accessible for the relation "is the successor of". [reroot]
    and [set] both turn an edge [t -> p] (or a fresh root [t]) into the
    edge [p -> t] with [t] a root, and keep every other edge. *)

Section Acc.
Context {L : Type} (eqL : forall x y : L, {x = y} + {x <> y}).

Definition succ_rel (next : L -> option L) (y x : L) : Prop := next x = Some y.

Lemma acc_root next x : next x = None -> Acc (succ_rel next) x.
Proof. intros h; constructor; intros y hy; unfold succ_rel in hy; congruence. Qed.

Lemma acc_flip (next next' : L -> option L) (t p : L) :
  next' t = None -> next' p = Some t ->
  (forall x, x <> t -> x <> p -> next' x = next x) ->
  forall x, Acc (succ_rel next) x -> Acc (succ_rel next') x.
Proof.
  intros ht hp hother.
  assert (At : Acc (succ_rel next') t) by (apply acc_root; exact ht).
  assert (Ap : Acc (succ_rel next') p).
  { constructor; intros y hy; unfold succ_rel in hy; rewrite hp in hy.
    injection hy as <-; exact At. }
  intros x hx; induction hx as [x _ IH].
  destruct (eqL x t) as [->|nt]; [exact At|].
  destruct (eqL x p) as [->|np]; [exact Ap|].
  constructor; intros y hy; unfold succ_rel in hy.
  rewrite (hother x nt np) in hy; exact (IH y hy).
Qed.

(** A path from [x] to a root, along [next]: the root reached. *)
Lemma acc_no_self next x y : Acc (succ_rel next) x -> next x = Some y -> x <> y.
Proof.
  intros hx hy ->; induction hx as [x _ IH]; exact (IH x hy hy).
Qed.

End Acc.
