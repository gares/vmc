(** Differential test of the conversion test (scripts/convdiff.sh):
    constructors of tag 245 and more, on an inductive type with 300
    non-constant constructors and 6 constant ones.

    [huge] is the output of [scripts/gen-bigind.sh]: [Hn] is the
    non-constant constructor of tag [n] ([H247] and [H299] have two
    arguments, [H248] a recursive one), [K0] ... [K5] are the constant
    constructors (immediate values 0 ... 5). The VM represents a
    constructor of tag [n >= 245] as a block of tag 245 whose field 0 is
    [n - 245]; a match switches on that field. *)

Declare ML Module "vmc.difftest-plugin".

Inductive huge : Set :=
| K0
| H0 (x : nat)
| H1 (x : nat)
| H2 (x : nat)
| H3 (x : nat)
| H4 (x : nat)
| H5 (x : nat)
| H6 (x : nat)
| H7 (x : nat)
| H8 (x : nat)
| H9 (x : nat)
| H10 (x : nat)
| H11 (x : nat)
| H12 (x : nat)
| H13 (x : nat)
| H14 (x : nat)
| H15 (x : nat)
| H16 (x : nat)
| H17 (x : nat)
| H18 (x : nat)
| H19 (x : nat)
| H20 (x : nat)
| H21 (x : nat)
| H22 (x : nat)
| H23 (x : nat)
| H24 (x : nat)
| H25 (x : nat)
| H26 (x : nat)
| H27 (x : nat)
| H28 (x : nat)
| H29 (x : nat)
| H30 (x : nat)
| H31 (x : nat)
| H32 (x : nat)
| H33 (x : nat)
| H34 (x : nat)
| H35 (x : nat)
| H36 (x : nat)
| H37 (x : nat)
| H38 (x : nat)
| H39 (x : nat)
| H40 (x : nat)
| H41 (x : nat)
| H42 (x : nat)
| H43 (x : nat)
| H44 (x : nat)
| H45 (x : nat)
| H46 (x : nat)
| H47 (x : nat)
| H48 (x : nat)
| H49 (x : nat)
| H50 (x : nat)
| H51 (x : nat)
| H52 (x : nat)
| H53 (x : nat)
| H54 (x : nat)
| H55 (x : nat)
| H56 (x : nat)
| H57 (x : nat)
| H58 (x : nat)
| H59 (x : nat)
| H60 (x : nat)
| H61 (x : nat)
| H62 (x : nat)
| H63 (x : nat)
| H64 (x : nat)
| H65 (x : nat)
| H66 (x : nat)
| H67 (x : nat)
| H68 (x : nat)
| H69 (x : nat)
| H70 (x : nat)
| H71 (x : nat)
| H72 (x : nat)
| H73 (x : nat)
| H74 (x : nat)
| H75 (x : nat)
| H76 (x : nat)
| H77 (x : nat)
| H78 (x : nat)
| H79 (x : nat)
| H80 (x : nat)
| H81 (x : nat)
| H82 (x : nat)
| H83 (x : nat)
| H84 (x : nat)
| H85 (x : nat)
| H86 (x : nat)
| H87 (x : nat)
| H88 (x : nat)
| H89 (x : nat)
| H90 (x : nat)
| H91 (x : nat)
| H92 (x : nat)
| H93 (x : nat)
| H94 (x : nat)
| H95 (x : nat)
| H96 (x : nat)
| H97 (x : nat)
| H98 (x : nat)
| H99 (x : nat)
| K1
| H100 (x : nat)
| H101 (x : nat)
| H102 (x : nat)
| H103 (x : nat)
| H104 (x : nat)
| H105 (x : nat)
| H106 (x : nat)
| H107 (x : nat)
| H108 (x : nat)
| H109 (x : nat)
| H110 (x : nat)
| H111 (x : nat)
| H112 (x : nat)
| H113 (x : nat)
| H114 (x : nat)
| H115 (x : nat)
| H116 (x : nat)
| H117 (x : nat)
| H118 (x : nat)
| H119 (x : nat)
| H120 (x : nat)
| H121 (x : nat)
| H122 (x : nat)
| H123 (x : nat)
| H124 (x : nat)
| H125 (x : nat)
| H126 (x : nat)
| H127 (x : nat)
| H128 (x : nat)
| H129 (x : nat)
| H130 (x : nat)
| H131 (x : nat)
| H132 (x : nat)
| H133 (x : nat)
| H134 (x : nat)
| H135 (x : nat)
| H136 (x : nat)
| H137 (x : nat)
| H138 (x : nat)
| H139 (x : nat)
| H140 (x : nat)
| H141 (x : nat)
| H142 (x : nat)
| H143 (x : nat)
| H144 (x : nat)
| H145 (x : nat)
| H146 (x : nat)
| H147 (x : nat)
| H148 (x : nat)
| H149 (x : nat)
| H150 (x : nat)
| H151 (x : nat)
| H152 (x : nat)
| H153 (x : nat)
| H154 (x : nat)
| H155 (x : nat)
| H156 (x : nat)
| H157 (x : nat)
| H158 (x : nat)
| H159 (x : nat)
| H160 (x : nat)
| H161 (x : nat)
| H162 (x : nat)
| H163 (x : nat)
| H164 (x : nat)
| H165 (x : nat)
| H166 (x : nat)
| H167 (x : nat)
| H168 (x : nat)
| H169 (x : nat)
| H170 (x : nat)
| H171 (x : nat)
| H172 (x : nat)
| H173 (x : nat)
| H174 (x : nat)
| H175 (x : nat)
| H176 (x : nat)
| H177 (x : nat)
| H178 (x : nat)
| H179 (x : nat)
| H180 (x : nat)
| H181 (x : nat)
| H182 (x : nat)
| H183 (x : nat)
| H184 (x : nat)
| H185 (x : nat)
| H186 (x : nat)
| H187 (x : nat)
| H188 (x : nat)
| H189 (x : nat)
| H190 (x : nat)
| H191 (x : nat)
| H192 (x : nat)
| H193 (x : nat)
| H194 (x : nat)
| H195 (x : nat)
| H196 (x : nat)
| H197 (x : nat)
| H198 (x : nat)
| H199 (x : nat)
| H200 (x : nat)
| H201 (x : nat)
| H202 (x : nat)
| H203 (x : nat)
| H204 (x : nat)
| H205 (x : nat)
| H206 (x : nat)
| H207 (x : nat)
| H208 (x : nat)
| H209 (x : nat)
| H210 (x : nat)
| H211 (x : nat)
| H212 (x : nat)
| H213 (x : nat)
| H214 (x : nat)
| H215 (x : nat)
| H216 (x : nat)
| H217 (x : nat)
| H218 (x : nat)
| H219 (x : nat)
| H220 (x : nat)
| H221 (x : nat)
| H222 (x : nat)
| H223 (x : nat)
| H224 (x : nat)
| H225 (x : nat)
| H226 (x : nat)
| H227 (x : nat)
| H228 (x : nat)
| H229 (x : nat)
| H230 (x : nat)
| H231 (x : nat)
| H232 (x : nat)
| H233 (x : nat)
| H234 (x : nat)
| H235 (x : nat)
| H236 (x : nat)
| H237 (x : nat)
| H238 (x : nat)
| H239 (x : nat)
| H240 (x : nat)
| H241 (x : nat)
| H242 (x : nat)
| H243 (x : nat)
| K2
| H244 (x : nat)
| H245 (x : nat)
| K3
| H246 (x : nat)
| H247 (x y : nat)
| H248 (h : huge)
| H249 (x : nat)
| H250 (x : nat)
| H251 (x : nat)
| H252 (x : nat)
| H253 (x : nat)
| H254 (x : nat)
| H255 (x : nat)
| H256 (x : nat)
| H257 (x : nat)
| H258 (x : nat)
| H259 (x : nat)
| H260 (x : nat)
| H261 (x : nat)
| H262 (x : nat)
| H263 (x : nat)
| H264 (x : nat)
| H265 (x : nat)
| H266 (x : nat)
| H267 (x : nat)
| H268 (x : nat)
| H269 (x : nat)
| H270 (x : nat)
| H271 (x : nat)
| H272 (x : nat)
| H273 (x : nat)
| H274 (x : nat)
| H275 (x : nat)
| H276 (x : nat)
| H277 (x : nat)
| H278 (x : nat)
| H279 (x : nat)
| H280 (x : nat)
| H281 (x : nat)
| H282 (x : nat)
| H283 (x : nat)
| H284 (x : nat)
| H285 (x : nat)
| H286 (x : nat)
| H287 (x : nat)
| H288 (x : nat)
| H289 (x : nat)
| H290 (x : nat)
| H291 (x : nat)
| H292 (x : nat)
| H293 (x : nat)
| H294 (x : nat)
| H295 (x : nat)
| H296 (x : nat)
| H297 (x : nat)
| H298 (x : nat)
| K4
| H299 (x y : nat)
| K5.

(** * A constructor against the same constructor *)
VMCConv "huge_same_243" (H243 1) with (H243 1).
VMCConv "huge_same_244" (H244 1) with (H244 1).
VMCConv "huge_same_245" (H245 1) with (H245 1).
VMCConv "huge_same_246" (H246 1) with (H246 1).
VMCConv "huge_same_247" (H247 1 2) with (H247 1 2).
VMCConv "huge_same_last" (H299 1 2) with (H299 1 2).
VMCConv "huge_same_beta_244" (H244 1) with ((fun x : nat => H244 x) 1).
VMCConv "huge_same_beta_245" (H245 1) with ((fun x : nat => H245 x) 1).
VMCConv "huge_same_beta_246" (H246 1) with ((fun x : nat => H246 x) 1).
VMCConv "huge_same_beta_last" (H299 1 2) with ((fun x y : nat => H299 y x) 2 1).
VMCConv "huge_same_nested" (H248 (H246 1)) with (H248 ((fun x : nat => H246 x) 1)).
VMCConv "huge_same_const_first" K0 with K0.
VMCConv "huge_same_const_mid" K3 with K3.
VMCConv "huge_same_const_last" K5 with K5.
(** Constructors as functions: eta-expanded closures. *)
VMCConv "huge_ctor_fun_245" H245 with (fun x : nat => H245 x).
VMCConv "huge_ctor_fun_last" H299 with (fun x y : nat => H299 x y).
VMCConv "huge_ctor_partial_last" (H299 1) with (fun y : nat => H299 1 y).
(** Under a binder: the block is built at run time (MAKEBLOCK), not a
    pre-built constant. *)
VMCConv "huge_open_245" (fun x : nat => H245 x) with (fun x : nat => H245 ((fun y : nat => y) x)).
VMCConv "huge_open_last" (fun x y : nat => H299 x y) with (fun x y : nat => H299 ((fun z : nat => z) x) y).

(** * A constructor against a different constructor, or different arguments *)
VMCConv "ne_huge_243_244" (H243 1) with (H244 1).
VMCConv "ne_huge_244_245" (H244 1) with (H245 1).
VMCConv "ne_huge_245_244" (H245 1) with (H244 1).
VMCConv "ne_huge_245_246" (H245 1) with (H246 1).
VMCConv "ne_huge_246_245" (H246 1) with (H245 1).
VMCConv "ne_huge_246_249" (H246 1) with (H249 1).
VMCConv "ne_huge_245_298" (H245 1) with (H298 1).
VMCConv "ne_huge_247_last" (H247 1 2) with (H299 1 2).
VMCConv "ne_huge_0_245" (H0 1) with (H245 1).
(** [H245 0] is the block [245 | 0 | 0] and [H246 0] is [245 | 1 | 0]. *)
VMCConv "ne_huge_245_246_zero" (H245 0) with (H246 0).
VMCConv "ne_huge_arg_244" (H244 1) with (H244 2).
VMCConv "ne_huge_arg_245" (H245 1) with (H245 2).
VMCConv "ne_huge_arg_246" (H246 1) with (H246 2).
VMCConv "ne_huge_arg_last_1" (H299 1 2) with (H299 3 2).
VMCConv "ne_huge_arg_last_2" (H299 1 2) with (H299 1 3).
VMCConv "ne_huge_nested" (H248 (H246 1)) with (H248 (H247 1 1)).
VMCConv "ne_huge_nested_arg" (H248 (H246 1)) with (H248 (H246 2)).
VMCConv "ne_huge_const" K2 with K3.
VMCConv "ne_huge_const_first_last" K0 with K5.
VMCConv "ne_huge_const_block_0" K0 with (H0 0).
VMCConv "ne_huge_const_block_245" K0 with (H245 0).
VMCConv "ne_huge_const_block_last" K5 with (H299 0 0).
VMCConv "ne_huge_open_245_246" (fun x : nat => H245 x) with (fun x : nat => H246 x).
VMCConv "ne_huge_open_244_245" (fun x : nat => H244 x) with (fun x : nat => H245 x).
VMCConv "ne_huge_ctor_fun" H245 with H246.

(** * A match stuck on a variable *)
VMCConv "huge_stuck_same"
  (fun h : huge => match h with H244 a => a | H245 a => S a | H246 a => S (S a) | H299 a b => b | K3 => 7 | _ => 0 end)
  with (fun h : huge => match h with H244 a => a | H245 a => S a | H246 a => S (S a) | H299 a b => b | K3 => 7 | _ => 0 end).
VMCConv "huge_stuck_beta"
  (fun h : huge => match h with H244 a => a | H245 a => S a | H246 a => S (S a) | H299 a b => b | K3 => 7 | _ => 0 end)
  with (fun h : huge => match h with H244 a => (fun x : nat => x) a | H245 a => (fun x : nat => S x) a
                                   | H246 a => S ((fun x : nat => S x) a) | H299 a b => (fun x y : nat => y) a b
                                   | K3 => (fun x : nat => x) 7 | _ => 0 end).
VMCConv "ne_huge_stuck_244"
  (fun h : huge => match h with H244 a => a | H245 a => S a | H246 a => S (S a) | H299 a b => b | K3 => 7 | _ => 0 end)
  with (fun h : huge => match h with H244 a => S a | H245 a => S a | H246 a => S (S a) | H299 a b => b | K3 => 7 | _ => 0 end).
VMCConv "ne_huge_stuck_245"
  (fun h : huge => match h with H244 a => a | H245 a => S a | H246 a => S (S a) | H299 a b => b | K3 => 7 | _ => 0 end)
  with (fun h : huge => match h with H244 a => a | H245 a => a | H246 a => S (S a) | H299 a b => b | K3 => 7 | _ => 0 end).
VMCConv "ne_huge_stuck_246"
  (fun h : huge => match h with H244 a => a | H245 a => S a | H246 a => S (S a) | H299 a b => b | K3 => 7 | _ => 0 end)
  with (fun h : huge => match h with H244 a => a | H245 a => S a | H246 a => S a | H299 a b => b | K3 => 7 | _ => 0 end).
VMCConv "ne_huge_stuck_last"
  (fun h : huge => match h with H244 a => a | H245 a => S a | H246 a => S (S a) | H299 a b => b | K3 => 7 | _ => 0 end)
  with (fun h : huge => match h with H244 a => a | H245 a => S a | H246 a => S (S a) | H299 a b => a | K3 => 7 | _ => 0 end).
VMCConv "ne_huge_stuck_const"
  (fun h : huge => match h with H244 a => a | H245 a => S a | H246 a => S (S a) | H299 a b => b | K3 => 7 | _ => 0 end)
  with (fun h : huge => match h with H244 a => a | H245 a => S a | H246 a => S (S a) | H299 a b => b | K3 => 8 | _ => 0 end).
VMCConv "ne_huge_stuck_const_last"
  (fun h : huge => match h with K5 => 1 | _ => 0 end)
  with (fun h : huge => match h with K5 => 2 | _ => 0 end).
VMCConv "ne_huge_stuck_default"
  (fun h : huge => match h with H245 a => a | _ => 0 end)
  with (fun h : huge => match h with H245 a => a | H298 a => a | _ => 0 end).
(** Branches that are functions (the shape of rocq-prover/rocq#22760). *)
VMCConv "huge_stuck_fun_same"
  (fun h : huge => match h return nat -> nat with H299 a b => fun c => b | _ => fun c => c end)
  with (fun h : huge => match h return nat -> nat with H299 a b => fun c => b | _ => fun c => c end).
VMCConv "ne_huge_stuck_fun_last"
  (fun h : huge => match h return nat -> nat with H299 a b => fun c => b | _ => fun c => c end)
  with (fun h : huge => match h return nat -> nat with H299 a b => fun c => a | _ => fun c => c end).
VMCConv "ne_huge_stuck_fun_246"
  (fun h : huge => match h return nat -> nat with H246 a => fun c => a | _ => fun c => c end)
  with (fun h : huge => match h return nat -> nat with H246 a => fun c => c | _ => fun c => c end).
(** A stuck match that rebuilds constructors of large tags. *)
VMCConv "huge_stuck_rebuild"
  (fun h : huge => match h with H245 a => H246 a | H246 a => H245 a | H299 a b => H247 b a | K4 => K5 | _ => h end)
  with (fun h : huge => match h with H245 a => H246 a | H246 a => H245 a | H299 a b => H247 b a | K4 => K5 | _ => h end).
VMCConv "ne_huge_stuck_rebuild"
  (fun h : huge => match h with H245 a => H246 a | H246 a => H245 a | H299 a b => H247 b a | K4 => K5 | _ => h end)
  with (fun h : huge => match h with H245 a => H246 a | H246 a => H246 a | H299 a b => H247 b a | K4 => K5 | _ => h end).

(** * A match that reduces on a constructor *)
VMCConv "huge_iota_243" (match H243 5 with H243 a => a | _ => 0 end) with 5.
VMCConv "huge_iota_244" (match H244 5 with H244 a => a | _ => 0 end) with 5.
VMCConv "huge_iota_245" (match H245 5 with H245 a => a | _ => 0 end) with 5.
VMCConv "huge_iota_246" (match H246 5 with H246 a => a | _ => 0 end) with 5.
VMCConv "huge_iota_247" (match H247 5 6 with H247 a b => b | _ => 0 end) with 6.
VMCConv "huge_iota_last_1" (match H299 5 6 with H299 a b => a | _ => 0 end) with 5.
VMCConv "huge_iota_last_2" (match H299 5 6 with H299 a b => b | _ => 0 end) with 6.
VMCConv "huge_iota_const_first" (match K0 with K0 => 1 | _ => 0 end) with 1.
VMCConv "huge_iota_const_mid" (match K3 with K3 => 1 | _ => 0 end) with 1.
VMCConv "huge_iota_const_last" (match K5 with K5 => 1 | _ => 0 end) with 1.
VMCConv "huge_iota_default_246" (match H246 5 with H245 a => a | _ => 0 end) with 0.
VMCConv "huge_iota_default_245" (match H245 5 with H246 a => a | H244 a => a | _ => 0 end) with 0.
VMCConv "huge_iota_nested" (match H248 (H246 5) with H248 (H246 a) => a | _ => 0 end) with 5.
VMCConv "huge_iota_applied"
  ((fun h : huge => match h with H244 a => a | H245 a => S a | H246 a => S (S a) | H299 a b => b | K3 => 7 | _ => 0 end) (H246 3))
  with 5.
VMCConv "huge_iota_applied_last"
  ((fun h : huge => match h with H244 a => a | H245 a => S a | H246 a => S (S a) | H299 a b => b | K3 => 7 | _ => 0 end) (H299 3 4))
  with 4.
VMCConv "huge_iota_rebuild"
  ((fun h : huge => match h with H245 a => H246 a | H246 a => H245 a | H299 a b => H247 b a | K4 => K5 | _ => h end) (H299 1 2))
  with (H247 2 1).
VMCConv "huge_iota_fun" (match H299 5 6 return nat -> nat with H299 a b => fun c => b | _ => fun c => c end) with (fun c : nat => 6).
VMCConv "ne_huge_iota_244" (match H244 5 with H244 a => a | _ => 0 end) with 6.
VMCConv "ne_huge_iota_245" (match H245 5 with H245 a => a | _ => 0 end) with 6.
VMCConv "ne_huge_iota_246" (match H246 5 with H246 a => a | _ => 0 end) with 6.
VMCConv "ne_huge_iota_246_default" (match H246 5 with H246 a => a | _ => 0 end) with 0.
VMCConv "ne_huge_iota_last" (match H299 5 6 with H299 a b => b | _ => 0 end) with 5.
VMCConv "ne_huge_iota_245_as_246" (match H245 5 with H246 a => a | _ => 0 end) with 5.
VMCConv "ne_huge_iota_246_as_245" (match H246 5 with H245 a => a | _ => 0 end) with 5.
VMCConv "ne_huge_iota_const" (match K3 with K3 => 1 | _ => 0 end) with 0.
VMCConv "ne_huge_iota_rebuild"
  ((fun h : huge => match h with H245 a => H246 a | H246 a => H245 a | H299 a b => H247 b a | K4 => K5 | _ => h end) (H245 1))
  with (H245 1).

VMCConvSummary.
