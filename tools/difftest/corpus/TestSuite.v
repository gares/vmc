(** Differential test, corpus 2: terms from Rocq's test-suite
    (rocq/test-suite/, Rocq V9.3.0) that fall in the fragment of the model
    (λ, application, constructors, match with its return type, sorts,
    inductive types, products; no constants, fix, cofix, primitives, let).
    Parameters and section variables of the original files become binders
    stripped by [VMCDiffOpen], i.e. free variables of the compiled term;
    definitions are unfolded into the compiled term. *)

Declare ML Module "vmc.difftest-plugin".

(** bugs/bug_4157.v: 257 constructors with arguments (tags >= 245 go
    through the nested switch on field 0). *)
Module Bug4157.
Inductive t :=
| C_0 : nat -> t
| C_1 : nat -> t
| C_2 : nat -> t
| C_3 : nat -> t
| C_4 : nat -> t
| C_5 : nat -> t
| C_6 : nat -> t
| C_7 : nat -> t
| C_8 : nat -> t
| C_9 : nat -> t
| C_10 : nat -> t
| C_11 : nat -> t
| C_12 : nat -> t
| C_13 : nat -> t
| C_14 : nat -> t
| C_15 : nat -> t
| C_16 : nat -> t
| C_17 : nat -> t
| C_18 : nat -> t
| C_19 : nat -> t
| C_20 : nat -> t
| C_21 : nat -> t
| C_22 : nat -> t
| C_23 : nat -> t
| C_24 : nat -> t
| C_25 : nat -> t
| C_26 : nat -> t
| C_27 : nat -> t
| C_28 : nat -> t
| C_29 : nat -> t
| C_30 : nat -> t
| C_31 : nat -> t
| C_32 : nat -> t
| C_33 : nat -> t
| C_34 : nat -> t
| C_35 : nat -> t
| C_36 : nat -> t
| C_37 : nat -> t
| C_38 : nat -> t
| C_39 : nat -> t
| C_40 : nat -> t
| C_41 : nat -> t
| C_42 : nat -> t
| C_43 : nat -> t
| C_44 : nat -> t
| C_45 : nat -> t
| C_46 : nat -> t
| C_47 : nat -> t
| C_48 : nat -> t
| C_49 : nat -> t
| C_50 : nat -> t
| C_51 : nat -> t
| C_52 : nat -> t
| C_53 : nat -> t
| C_54 : nat -> t
| C_55 : nat -> t
| C_56 : nat -> t
| C_57 : nat -> t
| C_58 : nat -> t
| C_59 : nat -> t
| C_60 : nat -> t
| C_61 : nat -> t
| C_62 : nat -> t
| C_63 : nat -> t
| C_64 : nat -> t
| C_65 : nat -> t
| C_66 : nat -> t
| C_67 : nat -> t
| C_68 : nat -> t
| C_69 : nat -> t
| C_70 : nat -> t
| C_71 : nat -> t
| C_72 : nat -> t
| C_73 : nat -> t
| C_74 : nat -> t
| C_75 : nat -> t
| C_76 : nat -> t
| C_77 : nat -> t
| C_78 : nat -> t
| C_79 : nat -> t
| C_80 : nat -> t
| C_81 : nat -> t
| C_82 : nat -> t
| C_83 : nat -> t
| C_84 : nat -> t
| C_85 : nat -> t
| C_86 : nat -> t
| C_87 : nat -> t
| C_88 : nat -> t
| C_89 : nat -> t
| C_90 : nat -> t
| C_91 : nat -> t
| C_92 : nat -> t
| C_93 : nat -> t
| C_94 : nat -> t
| C_95 : nat -> t
| C_96 : nat -> t
| C_97 : nat -> t
| C_98 : nat -> t
| C_99 : nat -> t
| C_100 : nat -> t
| C_101 : nat -> t
| C_102 : nat -> t
| C_103 : nat -> t
| C_104 : nat -> t
| C_105 : nat -> t
| C_106 : nat -> t
| C_107 : nat -> t
| C_108 : nat -> t
| C_109 : nat -> t
| C_110 : nat -> t
| C_111 : nat -> t
| C_112 : nat -> t
| C_113 : nat -> t
| C_114 : nat -> t
| C_115 : nat -> t
| C_116 : nat -> t
| C_117 : nat -> t
| C_118 : nat -> t
| C_119 : nat -> t
| C_120 : nat -> t
| C_121 : nat -> t
| C_122 : nat -> t
| C_123 : nat -> t
| C_124 : nat -> t
| C_125 : nat -> t
| C_126 : nat -> t
| C_127 : nat -> t
| C_128 : nat -> t
| C_129 : nat -> t
| C_130 : nat -> t
| C_131 : nat -> t
| C_132 : nat -> t
| C_133 : nat -> t
| C_134 : nat -> t
| C_135 : nat -> t
| C_136 : nat -> t
| C_137 : nat -> t
| C_138 : nat -> t
| C_139 : nat -> t
| C_140 : nat -> t
| C_141 : nat -> t
| C_142 : nat -> t
| C_143 : nat -> t
| C_144 : nat -> t
| C_145 : nat -> t
| C_146 : nat -> t
| C_147 : nat -> t
| C_148 : nat -> t
| C_149 : nat -> t
| C_150 : nat -> t
| C_151 : nat -> t
| C_152 : nat -> t
| C_153 : nat -> t
| C_154 : nat -> t
| C_155 : nat -> t
| C_156 : nat -> t
| C_157 : nat -> t
| C_158 : nat -> t
| C_159 : nat -> t
| C_160 : nat -> t
| C_161 : nat -> t
| C_162 : nat -> t
| C_163 : nat -> t
| C_164 : nat -> t
| C_165 : nat -> t
| C_166 : nat -> t
| C_167 : nat -> t
| C_168 : nat -> t
| C_169 : nat -> t
| C_170 : nat -> t
| C_171 : nat -> t
| C_172 : nat -> t
| C_173 : nat -> t
| C_174 : nat -> t
| C_175 : nat -> t
| C_176 : nat -> t
| C_177 : nat -> t
| C_178 : nat -> t
| C_179 : nat -> t
| C_180 : nat -> t
| C_181 : nat -> t
| C_182 : nat -> t
| C_183 : nat -> t
| C_184 : nat -> t
| C_185 : nat -> t
| C_186 : nat -> t
| C_187 : nat -> t
| C_188 : nat -> t
| C_189 : nat -> t
| C_190 : nat -> t
| C_191 : nat -> t
| C_192 : nat -> t
| C_193 : nat -> t
| C_194 : nat -> t
| C_195 : nat -> t
| C_196 : nat -> t
| C_197 : nat -> t
| C_198 : nat -> t
| C_199 : nat -> t
| C_200 : nat -> t
| C_201 : nat -> t
| C_202 : nat -> t
| C_203 : nat -> t
| C_204 : nat -> t
| C_205 : nat -> t
| C_206 : nat -> t
| C_207 : nat -> t
| C_208 : nat -> t
| C_209 : nat -> t
| C_210 : nat -> t
| C_211 : nat -> t
| C_212 : nat -> t
| C_213 : nat -> t
| C_214 : nat -> t
| C_215 : nat -> t
| C_216 : nat -> t
| C_217 : nat -> t
| C_218 : nat -> t
| C_219 : nat -> t
| C_220 : nat -> t
| C_221 : nat -> t
| C_222 : nat -> t
| C_223 : nat -> t
| C_224 : nat -> t
| C_225 : nat -> t
| C_226 : nat -> t
| C_227 : nat -> t
| C_228 : nat -> t
| C_229 : nat -> t
| C_230 : nat -> t
| C_231 : nat -> t
| C_232 : nat -> t
| C_233 : nat -> t
| C_234 : nat -> t
| C_235 : nat -> t
| C_236 : nat -> t
| C_237 : nat -> t
| C_238 : nat -> t
| C_239 : nat -> t
| C_240 : nat -> t
| C_241 : nat -> t
| C_242 : nat -> t
| C_243 : nat -> t
| C_244 : nat -> t
| C_245 : nat -> t
| C_246 : nat -> t
| C_247 : nat -> t
| C_248 : nat -> t
| C_249 : nat -> t
| C_250 : nat -> t
| C_251 : nat -> t
| C_252 : nat -> t
| C_253 : nat -> t
| C_254 : nat -> t
| C_255 : nat -> t
| C_256 : nat -> t.

Definition is_256 (x : t) : bool :=
  match x with
  | C_256 _ => true
  | _ => false
  end.

VMCDiff "bug_4157.is_256" ltac:(let v := eval cbv delta [is_256] in is_256 in exact v).
VMCDiff "bug_4157.is_256_C_256_0" ltac:(let v := eval cbv delta [is_256] in (is_256 (C_256 0)) in exact v).
VMCDiff "bug_4157.mk_C_256" (fun n : nat => C_256 n).
VMCDiff "bug_4157.mk_C_3" (fun n : nat => C_3 n).
VMCDiff "bug_4157.match_C_244_245" (fun x : t =>
  match x with C_244 n => C_245 n | C_245 n => C_244 n | C_256 n => C_0 n | _ => x end).
End Bug4157.

(** bugs/bug_13950.v: projection of a non-primitive record (a match). *)
Module Bug13950.
Record r := mk_r { x : unit }.
VMCDiff "bug_13950.f" ltac:(let v := eval cbv delta [x] in (fun y : r => y.(x)) in exact v).
End Bug13950.

(** bugs/bug_7076.v: a match with no branches and a dependent return type. *)
Module Bug7076.
Inductive A : nat -> id (nat->Type) := .
VMCDiff "bug_7076" (fun n m (x : A n m) => match x in A y z return y = z with end).
End Bug7076.

(** success/Case2.v *)
VMCDiff "Case2" (match 0 as n return (n = n) with
                 | O => refl_equal 0
                 | m => refl_equal m
                 end).

(** success/Case5.v, with the parameter [discr_l] as a free variable;
    [Case5_unfolded]: the same with the constant [not] (in the return
    type) unfolded and the resulting β-redexes reduced. *)
VMCDiffOpen 1 "Case5" (fun (discr_l : forall n : nat, S n <> 0) =>
  fun n : nat =>
   match n return (n = 0 \/ n <> 0) with
   | O => or_introl (0 <> 0) (refl_equal 0)
   | S O => or_intror (1 = 0) (discr_l 0)
   | S (S x) => or_intror (S (S x) = 0) (discr_l (S x))
   end).
VMCDiffOpen 1 "Case5_unfolded" ltac:(let v := eval cbv beta delta [not] in (fun (discr_l : forall n : nat, S n <> 0) =>
  fun n : nat =>
   match n return (n = 0 \/ n <> 0) with
   | O => or_introl (0 <> 0) (refl_equal 0)
   | S O => or_intror (1 = 0) (discr_l 0)
   | S (S x) => or_intror (S (S x) = 0) (discr_l (S x))
   end) in exact v).

(** success/Case7.v, with the parameter [inv_Empty] as a free variable. *)
Module Case7.
Inductive List (A : Set) : Set :=
  | Nil : List A
  | Cons : A -> List A -> List A.

Inductive Empty (A : Set) : List A -> Prop :=
    intro_Empty : Empty A (Nil A).

VMCDiffOpen 1 "Case7" (fun (inv_Empty : forall (A : Set) (a : A) (x : List A), ~ Empty A (Cons A a x)) =>
  fun (A : Set) (l : List A) =>
   match l return (Empty A l \/ ~ Empty A l) with
   | Nil _ => or_introl (~ Empty A (Nil A)) (intro_Empty A)
   | Cons _ a y as b => or_intror (Empty A b) (inv_Empty A a y)
   end).
VMCDiffOpen 1 "Case7_unfolded" ltac:(let v := eval cbv beta delta [not] in
  (fun (inv_Empty : forall (A : Set) (a : A) (x : List A), ~ Empty A (Cons A a x)) =>
  fun (A : Set) (l : List A) =>
   match l return (Empty A l \/ ~ Empty A l) with
   | Nil _ => or_introl (~ Empty A (Nil A)) (intro_Empty A)
   | Cons _ a y as b => or_intror (Empty A b) (inv_Empty A a y)
   end) in exact v).
End Case7.

(** success/Case11.v, with the section variables as free variables. *)
VMCDiffOpen 2 "Case11" (fun (Alpha Beta : Set) =>
  fun (c : sigT (fun a : Alpha => Beta)) =>
  match c with existT _ a b => (a, b) end).

(** success/Case22.v *)
Module Case22.
Inductive I' : let X := Set in X :=
| C' : I'.
VMCDiff "Case22.foo" (fun x : I' => match x with C' => true end).
End Case22.

(** success/CaseAlias.v: the non-recursive parts of [f] and [f2]. *)
Module CaseAlias.
Inductive expr : Set :=
  | b : expr -> expr -> expr
  | u : expr -> expr
  | a : expr
  | var : nat -> expr.
VMCDiffOpen 1 "CaseAlias.f_step" (fun (f : expr -> expr) => fun t : expr =>
  match t with
  | b t1 t2 => b (f t1) (f t2)
  | a => a
  | x => b t a
  end).
VMCDiffOpen 1 "CaseAlias.f2_step" (fun (f2 : expr -> expr) => fun t : expr =>
  match t with
  | b t1 t2 => b (f2 t1) (f2 t2)
  | a => a
  | x => b x a
  end).
End CaseAlias.

(** Standard library data: bool, option, list, pairs. *)
VMCDiff "negb" (fun b : bool => if b then false else true).
VMCDiff "andb" (fun b1 b2 : bool => if b1 then b2 else false).
VMCDiff "option_map" (fun (A B : Type) (f : A -> B) (o : option A) =>
  match o with Some a => Some (f a) | None => None end).
VMCDiff "list_head" (fun (A : Type) (d : A) (l : list A) => match l with nil => d | cons x _ => x end).
VMCDiff "swap" (fun (A B : Type) (p : A * B) => let (a, b) := p in (b, a)).
VMCDiff "pred" (fun n : nat => match n with 0 => 0 | S m => m end).
VMCDiff "S_S" (fun n : nat => S (S n)).

(** success/Case3.v: matches returning propositions, with the parameter
    [iguales] as a free variable. *)
Module Case3.
Inductive Le : nat -> nat -> Set :=
  | LeO : forall n : nat, Le 0 n
  | LeS : forall n m : nat, Le n m -> Le (S n) (S m).
VMCDiffOpen 1 "Case3.a" (fun iguales : forall (n m : nat) (h : Le n m), Prop =>
  match LeO 0 as h in (Le n m) return Prop with
  | LeO O => True
  | LeS (S x) (S y) H => iguales (S x) (S y) H
  | _ => False
  end).
VMCDiffOpen 1 "Case3.b" (fun iguales : forall (n m : nat) (h : Le n m), Prop =>
  match LeO 0 as h in (Le n m) return Prop with
  | LeO O => True
  | LeS (S x) O H => iguales (S x) 0 H
  | _ => False
  end).
VMCDiffOpen 1 "Case3.c" (fun iguales : forall (n m : nat) (h : Le n m), Prop =>
  fun n m (h : Le n m) =>
  match h in (Le n m) return Prop with
  | LeO O => True
  | LeS (S x) (S y) H => iguales (S x) (S y) H
  | _ => False
  end).
End Case3.

(** success/Case15.v: multiple pattern matching with a dependent return
    type. *)
VMCDiff "Case15" (fun x (y : Prop) z =>
   match x, y, z return (x = x \/ z = z) with
   | O, y, z' => or_introl (z' = z') (refl_equal 0)
   | _, y, O => or_intror _ (refl_equal 0)
   | x, y, _ => or_introl _ (refl_equal x)
   end).

(** success/CasesDep.v: forward dependencies, nested dependencies. *)
VMCDiff "CasesDep.forward" (fun (P : nat -> Prop) Q (A : P 0 -> Q) (B : forall n : nat, P (S n) -> Q)
     x =>
   match x return Q with
   | exist _ O H => A H
   | exist _ (S n) H => B n H
   end).
VMCDiff "CasesDep.nested" (fun x:{x|x=0}*nat+nat => match x with
      | inl ((exist _ 0 eq_refl),0) => None
      | _ => Some 0
      end).
VMCDiff "CasesDep.nested2" (fun x:{_:{x|x=0}|True}+nat => match x return option nat with
      | inl (exist _ (exist _ 0 eq_refl) I) => None
      | _ => Some 0
      end).

(** success/case_let_param.v: let-ins in the parameters and the
    constructor of an inductive type (genlambda's [Llet]). *)
Module CaseLetParam.
Inductive foo (x := tt) := Foo : forall (y := x), foo.
VMCDiff "case_let_param.get" (fun t : foo => match t with Foo _ y => y end).
End CaseLetParam.

VMCDiffSummary.
