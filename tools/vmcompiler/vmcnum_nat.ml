(* The conversions of numbers for the extraction with [nat] and [Z] as
   inductive types (tools/vmcompiler/nat/Extract.v): copied as vmcnum.ml. *)
module M = Vmc_compiler
let rec nat_of_int n = if n <= 0 then M.O else M.S (nat_of_int (n - 1))
let int_of_nat n =
  let rec go acc = function M.O -> acc | M.S n -> go (acc + 1) n in go 0 n
let int_of_pos p =
  let rec go = function M.XH -> 1 | M.XO p -> 2 * go p | M.XI p -> 2 * go p + 1 in go p
let int_of_z = function M.Z0 -> 0 | M.Zpos p -> int_of_pos p | M.Zneg p -> - int_of_pos p
let z0 = M.Z0
let rec pos_of_int n = if n = 1 then M.XH else if n land 1 = 0 then M.XO (pos_of_int (n / 2)) else M.XI (pos_of_int (n / 2))
let z_of_int n = if n = 0 then M.Z0 else if n > 0 then M.Zpos (pos_of_int n) else M.Zneg (pos_of_int (- n))
let zpred z = z_of_int (int_of_z z - 1)
let int_list_of_z_list l = List.rev (List.rev_map int_of_z l)
