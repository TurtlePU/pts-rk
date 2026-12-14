(* Test transport for the extracted Rocq function. The program receives an
   ordinary wire pair and prints the public claim followed by its MM1 proof. *)
open Pilot
open MM0FiniteSignature

let rec expr = function
  | EZ -> "z" | ENil -> "nil"
  | ES a -> op "s" [a] | EU a -> op "u" [a] | EV a -> op "v" [a]
  | EApp (a,b) -> op "app" [a;b] | EPi (a,b) -> op "pi" [a;b]
  | ELam (a,b) -> op "lam" [a;b] | ECons (a,b,c) -> op "cons" [a;b;c]
  | EVar _ -> failwith "metavariable in ground proof"
and op name args = "(" ^ name ^ " " ^ String.concat " " (List.map expr args) ^ ")"

let read_tree input =
  let byte () = input_byte input in
  let numeral () =
    let n = Native_nat.read input in
    if n > 255L then failwith "numeral outside unary pilot";
    MM0NativeSyntax.quote_nat (Int64.to_int n)
  in
  let rec read () =
    match byte () with
    | 0 -> EU (numeral ())
    | 1 -> EV (numeral ())
    | 2 -> let f = read () in EApp (f, read ())
    | 3 -> let a = read () in ELam (a, read ())
    | 4 -> let a = read () in EPi (a, read ())
    | _ -> failwith "unknown native constructor"
  in read ()

let rec proof names (Apply (rule, args, ps)) =
  let name = List.assoc rule names in
  let actuals = List.map (fun x -> "$ " ^ expr x ^ " $") args in
  "(! " ^ String.concat " " (name :: actuals @ List.map (proof names) ps) ^ ")"

let () =
  let names = In_channel.with_open_text Sys.argv.(1) In_channel.input_all
              |> String.trim |> String.split_on_char '\n' in
  let rules = List.combine MM0FiniteAxioms.all_axioms names in
  let left = read_tree stdin in
  let right = read_tree stdin in
  if In_channel.input_char stdin <> None then failwith "trailing native input";
  let claim, derivation =
    match Sys.argv.(2) with
    | "typed" ->
        "h " ^ expr left ^ " " ^ expr right, Option.get (from_wire_trees left right)
    | "cut" ->
        let out, tree = Option.get (cut 0 left right) in
        "sub z " ^ expr left ^ " " ^ expr right ^ " " ^ expr out, tree
    | _ -> failwith "expected typed or cut"
  in
  print_endline claim;
  print_endline (proof rules derivation)
