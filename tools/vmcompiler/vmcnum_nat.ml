(* The conversions of numbers for the extraction with [nat] and [Z] as
   inductive types (Extract.v with NUMBERS=nat): copied as vmcnum.ml. *)
module M = Vmc_compiler
let rec nat_of_int n = if n <= 0 then M.O else M.S (nat_of_int (n - 1))
let int_of_nat n =
  let rec go acc = function M.O -> acc | M.S n -> go (acc + 1) n in go 0 n
let int_of_pos p =
  let rec go = function M.XH -> 1 | M.XO p -> 2 * go p | M.XI p -> 2 * go p + 1 in go p
let int_of_z = function M.Z0 -> 0 | M.Zpos p -> int_of_pos p | M.Zneg p -> - int_of_pos p
let z0 = M.Z0
