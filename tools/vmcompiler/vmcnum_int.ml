(* The conversions of numbers for the extraction with [nat] and [Z] as
   OCaml's [int] (tools/extraction/Extract.v): copied as vmcnum.ml. *)
let nat_of_int (n : int) : int = n
let int_of_nat (n : int) : int = n
let int_of_z (n : int) : int = n
let z0 = 0
let zpred z = z - 1
let int_list_of_z_list (l : int list) : int list = l
