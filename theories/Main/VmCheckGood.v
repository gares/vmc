(** * The foreign words of [VmCheck] are inert

    The foreign word of a name of the program is an integer, inert in every
    heap; that of the key [relkey_key n] is inert in a heap holding the
    block [RelKey n] at [relkey_blk n], as the atom table of the loaded
    state and the payloads of the fresh variables do ([vm_pay_inert]). *)
From Stdlib Require Import ssreflect ssrfun ZArith List.
Import ListNotations.
From VMC.Machine Require Values.
From VMC.Repr Require Import Model.
From VMC.Refine Require Import ConvL3 ReprGood.
From VMC.Spec Require PrimRed.
From VMC.Main Require Import VmCheck.

Lemma vm_fw_inert_int h k : is_relkey k = false -> inert h (fw k).
Proof. by move=> /fw_int ->. Qed.

Lemma vm_fw_inert_rel h n :
  base.lookup (relkey_blk n) h = Some (Block Values.relkey_tag [WInt (Z.of_nat n)]) ->
  inert h (fw (relkey_key n)).
Proof.
  case: (is_relkey_key n) => Hr Hn Hb. rw /fw Hr Hn /=. by exists Values.relkey_tag, [Z.of_nat n].
Qed.

Lemma vm_pay_inert `{PT : PrimRed.prim_table} cs ids ss us : pay_inert (dec cs ids ss us).
Proof.
  move=> h [z|b|t|c|c|b k] //= n.
  move=> /dec_relkey_inv [Hb _] _. by exists Values.relkey_tag, [Z.of_nat n].
Qed.
