(** Differential test, corpus 13: primitive arrays ([Lparray] and the
    six operations on arrays, [Lprim] of a [caml_prim]).

    A literal [Array (u, t, def, ty)] is [Lparray (args, def)], its
    universe and type dropped (genlambda.ml:766-768). Its compilation
    (vmbytegen.ml:805-818): when every element is a value
    ([Vmlambda.as_value 0], the empty literal included), the default, PUSH,
    the elements as one blob (GETGLOBAL of a [val] relocation of tag 0),
    MAKEBLOCK2 0, MAKEBLOCK1 0 and a copy (CHECKCAMLCALL1 whose label is
    the instruction itself); otherwise the default, PUSH, the elements
    (last first), MAKEBLOCK(n) 0, MAKEBLOCK2 0, MAKEBLOCK1 0, with no
    copy. An operation [make], [get], [default], [set], [copy] or [length]
    applied to its type parameter and all its arguments is [Lprim], compiled
    to the real arguments (the first one in the accumulator) and
    CHECKCAMLCALL1, CHECKCAMLCALL2, CHECKCAMLCALL2_1 or CHECKCAMLCALL3_1,
    the label of the fallback and the slot of the OCaml function
    ([caml_prim] relocation); the fallback, emitted after the code, pushes
    the arguments and the type parameter, gets the constant at its
    universe instance and applies it (SHORT_APPLY), then branches back
    (BRANCH) or returns. With fewer arguments, the eta-expansion; with more,
    an application of the result.

    Every term is also translated by the model itself (the [[translation]]
    lines, trdiff.ml): the literals and the operations are quoted as
    TemplateRocq quotes them (a [tPrim] literal, an axiom polymorphic in
    one universe). *)

Declare ML Module "vmc.difftest-plugin".

From Corelib Require Import PrimInt63 PrimArray.
Open Scope uint63_scope.

Axiom ax : array int.
Axiom ai : int.
Axiom A0 : Type.
Axiom a0 : A0.

Inductive color := Red | Green | Blue.
Inductive box := Box (n : int) (c : color).

(** ** Literals *)

VMCDiff "lit_const" [| 1; 2; 3 | 0 |].
VMCDiff "lit_empty" [| | 0 |].
VMCDiff "lit_empty_nat" [| | O |].
VMCDiff "lit_one" [| 7 | 7 |].
VMCDiff "lit_ctors" [| Red; Green; Blue | Red |].
VMCDiff "lit_bools" [| true; false | true |].
(** elements that are pre-built blocks ([Lval]) *)
VMCDiff "lit_blocks" [| Box 1 Red; Box 2 Blue | Box 0 Green |].
VMCDiff "lit_options" [| Some 1; None; Some 3 | None |].
(** a non-constant default: the elements are still one blob *)
VMCDiff "lit_const_def_var" (fun d : int => [| 1; 2 | d |]).
VMCDiff "lit_const_def_axiom" [| 1; 2 | ai |].
(** non-constant elements *)
VMCDiff "lit_var" (fun x : int => [| x; 1 | 0 |]).
VMCDiff "lit_var_last" (fun x : int => [| 1; 2; x | 0 |]).
VMCDiff "lit_vars" (fun x y z : int => [| z; y; x | x |]).
VMCDiff "lit_axiom" [| ai; ai | 0 |].
VMCDiff "lit_app" (fun x : int => [| add x 1 | 0 |]).
VMCDiff "lit_ctor_var" (fun x : int => [| Box x Red | Box 0 Red |]).
VMCDiff "lit_funs" [| (fun x : int => x); (fun x => add x x) | (fun x => x) |].
VMCDiff "lit_four" (fun x : int => [| x; x; x; x | x |]).
VMCDiff "lit_types" [| nat; bool | nat |].
VMCDiff "lit_sorts" [| Set; Prop | Set |].
VMCDiff "lit_poly_elem" (fun (A : Type) (a : A) => [| a; a | a |]).
VMCDiff "lit_open_type" (fun (A : Type) (a : A) => [| | a |]).
(** nested literals: an array is never a value, so the outer literal is
    built by MAKEBLOCK *)
VMCDiff "lit_nested" [| [| 1 | 0 |]; [| | 0 |] | [| 2; 3 | 4 |] |].
VMCDiff "lit_nested_var" (fun x : int => [| [| x | 0 |] | [| | x |] |]).
VMCDiff "lit_nested3" [| [| [| 1 | 0 |] | [| | 0 |] |] | [| | [| | 0 |] |] |].
(** 300 elements: MAKEBLOCK of more than 256 fields
    (caml_alloc_shr, rocq_interp.c:1034-1038) *)
VMCDiff "lit_big_var" (fun x : int => [| x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x | x |]).
VMCDiff "lit_big_const" [| 0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31; 32; 33; 34; 35; 36; 37; 38; 39; 40; 41; 42; 43; 44; 45; 46; 47; 48; 49; 50; 51; 52; 53; 54; 55; 56; 57; 58; 59; 60; 61; 62; 63; 64; 65; 66; 67; 68; 69; 70; 71; 72; 73; 74; 75; 76; 77; 78; 79; 80; 81; 82; 83; 84; 85; 86; 87; 88; 89; 90; 91; 92; 93; 94; 95; 96; 97; 98; 99; 100; 101; 102; 103; 104; 105; 106; 107; 108; 109; 110; 111; 112; 113; 114; 115; 116; 117; 118; 119; 120; 121; 122; 123; 124; 125; 126; 127; 128; 129; 130; 131; 132; 133; 134; 135; 136; 137; 138; 139; 140; 141; 142; 143; 144; 145; 146; 147; 148; 149; 150; 151; 152; 153; 154; 155; 156; 157; 158; 159; 160; 161; 162; 163; 164; 165; 166; 167; 168; 169; 170; 171; 172; 173; 174; 175; 176; 177; 178; 179; 180; 181; 182; 183; 184; 185; 186; 187; 188; 189; 190; 191; 192; 193; 194; 195; 196; 197; 198; 199; 200; 201; 202; 203; 204; 205; 206; 207; 208; 209; 210; 211; 212; 213; 214; 215; 216; 217; 218; 219; 220; 221; 222; 223; 224; 225; 226; 227; 228; 229; 230; 231; 232; 233; 234; 235; 236; 237; 238; 239; 240; 241; 242; 243; 244; 245; 246; 247; 248; 249; 250; 251; 252; 253; 254; 255; 256; 257; 258; 259; 260; 261; 262; 263; 264; 265; 266; 267; 268; 269; 270; 271; 272; 273; 274; 275; 276; 277; 278; 279; 280; 281; 282; 283; 284; 285; 286; 287; 288; 289; 290; 291; 292; 293; 294; 295; 296; 297; 298; 299 | 0 |].
(** under binders, in a let *)
VMCDiff "lit_under_lam" (fun (x : int) (y : int) => [| y | x |]).
VMCDiff "lit_let" (let t := [| 1; 2 | 0 |] in (t, t)).
VMCDiff "lit_let_var" (fun x : int => let t := [| x | x |] in [| t; t | t |]).
VMCDiffOpen 2 "lit_open" (fun (x : int) (t : array int) => [| x | 0 |]).
Definition lit_def := [| 1; 2 | 0 |].
VMCDiff "lit_const_ref" lit_def.
VMCDiffBody "body_lit_def" lit_def.

(** ** The six operations, applied *)

VMCDiff "make_lit" (make 3 0).
VMCDiff "make_var" (fun (n : int) (v : bool) => make n v).
VMCDiff "make_big" (make 9223372036854775807 true).
VMCDiff "get_lit" (get [| 1; 2 | 0 |] 1).
VMCDiff "get_oob" ([| 1; 2 | 0 |].[5]).
VMCDiff "get_var" (fun (t : array int) (i : int) => t.[i]).
VMCDiff "get_axiom" (get ax ai).
VMCDiff "default_lit" (default [| 1 | 9 |]).
VMCDiff "default_var" (fun t : array bool => default t).
VMCDiff "set_lit" ([| 1; 2 | 0 |].[0 <- 5]).
VMCDiff "set_var" (fun (t : array int) (i v : int) => t.[i <- v]).
VMCDiff "set_axiom" (set ax 0 ai).
VMCDiff "copy_lit" (copy [| 1 | 0 |]).
VMCDiff "copy_var" (fun t : array nat => copy t).
VMCDiff "length_lit" (length [| 1; 2; 3 | 0 |]).
VMCDiff "length_empty" (length [| | 0 |]).
VMCDiff "length_var" (fun t : array color => length t).
VMCDiff "ops_chain" (fun (t : array int) => (t.[0 <- 1]).[1 <- t.[0]].[2]).
VMCDiff "ops_nested_arr" (fun (t : array (array int)) => t.[0].[1]).
VMCDiff "ops_get_lit_var" (fun i : int => [| 1; 2 | 0 |].[i]).
VMCDiff "ops_length_make" (fun n : int => length (make n Red)).
VMCDiff "ops_int" (fun (t : array int) => add (length t) t.[0]).
VMCDiff "ops_open_type" (fun (A : Type) (t : array A) (i : int) => t.[i]).
VMCDiff "ops_axiom_type" (fun (t : array A0) => t.[0 <- a0]).
VMCDiffOpen 2 "ops_open" (fun (t : array int) (i : int) => t.[i <- t.[i]]).
VMCDiff "max_length" max_length.
(** an alias of an operation is compiled as a defined constant, not as an
    alias (vmbytegen.ml:993-1000) *)
Definition myget := @get.
Definition mylen := @length int.
VMCDiff "alias_get" (myget int [| 1 | 0 |] 0).
VMCDiff "alias_get_partial" (myget bool).
VMCDiff "alias_len" (mylen [| 1 | 0 |]).
VMCDiffBody "body_myget" myget.
VMCDiffBody "body_mylen" mylen.

(** ** Partial applications and over-applications *)

VMCDiff "make_partial0" (@make int).
VMCDiff "make_partial1" (@make int 3).
VMCDiff "get_partial0" (@get bool).
VMCDiff "get_partial1" (@get int [| 1 | 0 |]).
VMCDiff "set_partial2" (fun t : array int => @set int t 0).
VMCDiff "set_partial1" (@set nat).
VMCDiff "default_partial" (@default int).
VMCDiff "copy_partial" (@copy int).
VMCDiff "length_partial" (@length color).
VMCDiff "get_unapplied" (@get).
VMCDiff "set_unapplied" (@set).
VMCDiff "get_over" (fun (t : array (int -> int)) => t.[0] 5).
VMCDiff "default_over" (fun (t : array (int -> int -> int)) (x : int) => default t x x).
VMCDiff "partial_map" (fun f : (array int -> int -> int) -> int => f (@get int)).
VMCDiff "partial_let" (let g := @get int [| 1; 2 | 0 |] in (g 0, g 1)).

(** ** In matches and fixpoints *)

VMCDiff "match_scrut" (fun t : array color =>
  match t.[0] with Red => 0 | Green => 1 | Blue => 2 end).
VMCDiff "match_branch" (fun (b : bool) (t : array int) =>
  if b then t.[0 <- 1] else copy t).
VMCDiff "match_branch_lit" (fun (b : bool) (x : int) =>
  if b then [| x | 0 |] else [| 1; 2 | 3 |]).
VMCDiff "match_return" (fun (b : bool) =>
  match b return (if b then array int else int) with true => [| | 0 |] | false => 0 end).
VMCDiff "match_box" (fun (t : array box) =>
  match t.[0] with Box n c => [| n | n |] end).
Fixpoint fill (n : nat) (t : array int) : array int :=
  match n with O => t | S m => fill m t.[of_nat m <- 1] end
with of_nat (n : nat) : int := match n with O => 0 | S m => add (of_nat m) 1 end.
VMCDiff "fix_fill" fill.
VMCDiff "fix_fill_applied" (fill 3 (make 3 0)).
VMCDiff "fix_inline" (fix sum (n : nat) (t : array int) : int :=
  match n with O => 0 | S m => add t.[0] (sum m t.[0 <- 1]) end).
VMCDiff "fix_lit" (fix f (n : nat) : array nat := match n with O => [| | O |] | S m => [| n; m | n |] end).
VMCDiffBody "body_fill" fill.
VMCDiffBody "body_of_nat" of_nat.
CoInductive Stream := Cons (hd : array int) (tl : Stream).
VMCDiff "cofix_arr" (let cofix s : Stream := Cons [| 1 | 0 |] s in s).

(** ** Polymorphic uses: the instance of the operation is a universe
    variable of the body (SUBSTINSTANCE in the fallback code) *)

Polymorphic Definition pget@{u} {A : Type@{u}} (t : array@{u} A) (i : int) : A := t.[i].
Polymorphic Definition pset@{u} {A : Type@{u}} (t : array@{u} A) (i : int) (a : A) : array@{u} A :=
  t.[i <- a].
Polymorphic Definition pmake@{u} {A : Type@{u}} (a : A) : array@{u} A := make 3 a.
Polymorphic Definition plit@{u} {A : Type@{u}} (a : A) : array@{u} A := [| a; a | a |].
Polymorphic Definition plit_const@{u} : array@{u} nat := [| O; S O | O |].
Polymorphic Definition plen@{u} {A : Type@{u}} (t : array@{u} A) : int := length t.
Polymorphic Definition pcopy_default@{u} {A : Type@{u}} (t : array@{u} A) : A := default (copy t).
Polymorphic Definition pget_partial@{u} {A : Type@{u}} : array@{u} A -> int -> A := @get A.
Polymorphic Definition parr_types@{u v w | u < v, v < w} : array@{w} Type@{v} := [| Type@{u} | Type@{u} |].
Polymorphic Definition pnested@{u} {A : Type@{u}} (t : array@{u} (array@{u} A)) : A := t.[0].[0].
VMCDiffBody "body_pget" pget.
VMCDiffBody "body_pset" pset.
VMCDiffBody "body_pmake" pmake.
VMCDiffBody "body_plit" plit.
VMCDiffBody "body_plit_const" plit_const.
VMCDiffBody "body_plen" plen.
VMCDiffBody "body_pcopy_default" pcopy_default.
VMCDiffBody "body_pget_partial" pget_partial.
VMCDiffBody "body_parr_types" parr_types.
VMCDiffBody "body_pnested" pnested.
VMCDiff "pget_call" (pget [| 1; 2 | 0 |] 1).
VMCDiff "pset_call" (fun t : array nat => pset t 0 O).
VMCDiff "pmake_call" (pmake true).
VMCDiff "plit_call" (fun x : int => plit x).
VMCDiff "plen_partial" (@plen int).
VMCDiff "pget_closed_inst" (@pget@{Set} nat).
Polymorphic Definition puse@{u} {A : Type@{u}} (t : array@{u} A) : A := pget@{u} (pset@{u} t 0 (default t)) 0.
VMCDiffBody "body_puse" puse.

VMCDiffSummary.
