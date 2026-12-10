(* Render the extracted numbered calls as explicit MM1 proof applications. *)
open Catalogue
open MM0FiniteSignature

let rec expr = function
  | EZ -> "z" | ENil -> "nil"
  | ES a -> op "s" [a] | EU a -> op "u" [a] | EV a -> op "v" [a]
  | EApp (a,b) -> op "app" [a;b] | EPi (a,b) -> op "pi" [a;b]
  | ELam (a,b) -> op "lam" [a;b] | ECons (a,b,c) -> op "cons" [a;b;c]
  | EVar _ -> failwith "metavariable in ground proof"
and op name args = "(" ^ name ^ " " ^ String.concat " " (List.map expr args) ^ ")"

let () =
  let names = In_channel.with_open_text Sys.argv.(1) In_channel.input_all
    |> String.trim |> String.split_on_char '\n' |> Array.of_list in
  let package = sample (int_of_string Sys.argv.(2)) in
  let commands = Array.of_list package.calls in
  let proofs = Array.make (Array.length commands) "" in
  Array.iteri (fun i cmd ->
    let args = List.map (fun x -> "$ " ^ expr x ^ " $") cmd.actuals in
    let premises = List.map (fun j -> assert (j >= 0 && j < i); proofs.(j)) cmd.refs in
    proofs.(i) <- "(! " ^ String.concat " " (names.(cmd.rule_id) :: args @ premises) ^ ")"
  ) commands;
  match package.claim with
  | PH, [m;t] ->
      Printf.printf "h %s %s\n%s\n%d\n" (expr m) (expr t) proofs.(package.root) (Array.length commands)
  | _ -> failwith "expected a ground typing judgment"
