(* The only adapters here read octets, print decoded values and parse request
   operands. All width selection, offsets, framing and emission are extracted. *)
open Byte_oracle
let reject () = exit 1
let dec = Z.of_string
let natlist f xs = "[" ^ String.concat "," (List.map f xs) ^ "]"
let opt f = function None -> "null" | Some v -> f v
let row r =
  let ((kind,ds),(result,(schema,program))) = row_fields r in
  Printf.printf "[%s,%s,%s,%s,%s]\n" (Z.to_string kind) (natlist Z.to_string ds)
    (opt Z.to_string result) (opt (natlist Z.to_string) schema) (opt (natlist Z.to_string) program)
let req line = match String.split_on_char ' ' line with
  | ["F";n] -> Field (dec n)
  | ["R"] -> Reset
  | [s;a;b] when s="P" || s="C" -> Compare (s="C",dec a,dec b)
  | _ -> reject ()
let requests () =
  let rec loop acc = match input_line stdin with
    | "" -> List.rev acc | line -> loop (req line :: acc) | exception End_of_file -> List.rev acc in
  loop []
let octets raw = List.init (String.length raw) (fun i -> Z.of_int (Char.code raw.[i]))
let match_graph () =
  let ps=Hashtbl.create 32 and ops=Hashtbl.create 32 and atoms=Hashtbl.create 32 and used=Hashtbl.create 16 in
  In_channel.input_all stdin |> String.split_on_char '\n' |> List.iter (fun line ->
    match String.split_on_char ' ' line with
    | [""] -> ()
    | ["A";p;e] -> Hashtbl.replace ps (dec p) (Actual (dec e))
    | ["D";p;z] -> Hashtbl.replace ps (dec p) (Private_atom (dec z))
    | "P"::p::h::xs -> Hashtbl.replace ps (dec p) (Branch (dec h,List.map dec xs))
    | "E"::e::h::xs -> Hashtbl.replace ops (dec e) (dec h,List.map dec xs)
    | ["N";e;s;n] -> Hashtbl.replace atoms (dec e) (dec s,dec n)
    | ["U";n] -> Hashtbl.replace used (dec n) ()
    | ["?";f;p;e] -> print_endline (string_of_bool (check_match (Hashtbl.find ps)
        (Hashtbl.find_opt ops) (Hashtbl.find_opt atoms) (Hashtbl.mem used) (dec f) (dec p) (dec e)))
    | _ -> reject ())
let () = match Sys.argv.(1) with
  | "match" -> match_graph ()
  | "dummy" ->
    In_channel.input_all stdin |> String.split_on_char '\n' |> List.iter (fun line ->
      match String.split_on_char ' ' line with
      | [""] -> () | [a;b;c] -> print_endline (string_of_bool (dummy_case (dec a) (dec b) (dec c)))
      | _ -> reject ())
  | "emit" ->
    List.iter (fun n -> output_byte stdout (Z.to_int n)) (write_release (requests ()))
  | "pins" ->
    let rs = requests () in
    if not (public_pins rs (octets (In_channel.input_all stdin))) then reject ()
  | mode ->
    let raw = In_channel.input_all stdin in
    let size = String.length raw in
    let byte i = Z.of_int (Char.code raw.[i]) in
    let load i = if Z.fits_int i && Z.to_int i<size then byte (Z.to_int i) else Z.zero in
    if mode="shared-file" then
      (match shared_prefix (Z.of_int size) load with Some xs -> List.iter (fun n -> output_byte stdout (Z.to_int n)) xs | None -> reject ())
    else if mode="mmb" || mode="schema" || mode="projection" || mode="shared" then
      (match source (Z.of_int size) load with
       | Some rows when mode="mmb" -> List.iter row rows
       | Some rows when mode="schema" -> (match compiled_clause rows (dec Sys.argv.(2)) with
         | Some xs -> List.iter (fun n -> print_endline (Z.to_string n)) xs | None -> reject ())
       | Some rows when mode="projection" && check_projection rows -> ()
       | Some rows when mode="shared" && check_shared rows -> () | _ -> reject ())
    else let bs=List.init size byte in match mode with
    | "read" -> (match read_release bs with Some(_,es) -> Printf.printf "%d\n" (List.length es) | None -> reject ())
    | "layout" -> (match public_layout bs with Some es -> Printf.printf "%d\n" (List.length es) | None -> reject ())
    | "stores" -> if not (check_stores bs) then reject ()
    | "stock" -> if not (accepted_bytes bs) then reject ()
    | "public" -> (match manifest bs with Some((k,t),rs) -> Printf.printf "%s %d %d\n" (Z.to_string k)
         (Option.fold ~none:0 ~some:List.length t) (List.length rs) | None -> reject ())
    | _ -> reject ()
