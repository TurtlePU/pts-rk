(* Transport integers are unsigned big-endian words. Parse sequentially,
   since OCaml does not prescribe evaluation order for constructor fields. *)
open Reader
open MM0FiniteSignature

let word () =
  let n = input_binary_int stdin in
  if n < 0 || n > 262144 then failwith "oversized trace field";
  n
let items read =
  let n = word () in List.init n (fun _ -> read ())
let sort () = match word () with 0 -> NAT | 1 -> TM | 2 -> TEL | _ -> failwith "sort"
let rec expr () = match word () with
  | 0 -> EZ | 1 -> ES (expr ()) | 2 -> EU (expr ()) | 3 -> EV (expr ())
  | 4 -> let a = expr () in EApp (a, expr ())
  | 5 -> let a = expr () in EPi (a, expr ())
  | 6 -> let a = expr () in ELam (a, expr ())
  | 7 -> ENil
  | 8 -> let a = expr () in let b = expr () in ECons (a,b,expr ())
  | 9 -> EVar (word ())
  | _ -> failwith "constructor"
let atom () =
  let pred = [|PLe; PLt; PMax; PLift; PSub; PRed; PStel; PPrefix; PForm; PAx; PH|].(word ()) in
  pred, items expr
let schema () =
  let variables = items sort in let premises = items atom in
  {variables; premises; conclusion = atom ()}
let call () =
  let rule_id = word () in let actuals = items expr in {rule_id; actuals; refs = items word}

(* Optional pin in canonical native wire syntax. The operational unary numeral
   cap keeps a tiny binary pin from expanding to a huge Hilbert numeral. *)
exception Limit of string
let read_pin ic =
  let remaining = ref 262144 in
  let charge n =
    if n > !remaining then raise (Limit "expanded native pin exceeds trace limit");
    remaining := !remaining - n
  in
  let numeral n = charge (n + 1); MM0NativeSyntax.quote_nat n in
  let byte () = input_byte ic in
  let rec rank n = match byte () with
    | 0 -> numeral n
    | d -> let next = n * 255 + d in
           if next > 65535 then raise (Limit "rank exceeds pin limit") else rank next
  in
  let rec tree () = charge 1; match byte () with
    | 0 -> EU (rank 0)
    | 1 -> let i = Int32.to_int (String.get_int32_le (really_input_string ic 4) 0) in
           if i < 0 || i > 65535 then raise (Limit "index exceeds pin limit");
           EV (numeral i)
    | 2 -> let a = tree () in EApp (a, tree ())
    | 3 -> let a = tree () in ELam (a, tree ())
    | 4 -> let a = tree () in EPi (a, tree ())
    | _ -> failwith "invalid native pin"
  in
  let m = tree () in let t = tree () in
  if In_channel.input_char ic <> None then failwith "trailing pin bytes";
  PH,[m;t]

(* The native input is checked by the host before invoking the extracted
   producer. Keep this transport bounded even if called directly. *)
let produce path =
  match read_pin stdin with
  | PH,[left;right] ->
    let decode t = match MM0NativeSyntax.decode_term 0 t with
      | Some x -> x | None -> failwith "ill-scoped native pair" in
    let rec write = function
      | EZ -> print_char 'z'
      | ES a -> form "s" [a] | EU a -> form "u" [a] | EV a -> form "v" [a]
      | EApp(a,b) -> form "app" [a;b] | EPi(a,b) -> form "pi" [a;b]
      | ELam(a,b) -> form "lam" [a;b] | _ -> failwith "unexpected native constructor"
    and form name args =
      print_char '('; print_string name;
      List.iter (fun a -> print_char ' '; write a) args; print_char ')' in
    begin match export_pair (decode left) (decode right) with
    | None -> prerr_endline "MMB export exceeds the representable profile"; exit 2
    | Some (_,file) ->
      Out_channel.with_open_bin path (fun oc -> List.iter (output_byte oc) file);
      print_string "h "; write left; print_char ' '; write right
    end
  | _ -> failwith "expected a native pair"

let consume () =
    let schemas = items schema in let claim = atom () in
    let calls = items call in let root = word () in
    if In_channel.input_char stdin <> None then failwith "trailing trace words";
    let pin = match Array.to_list Sys.argv with
      | [_] -> None
      | [_; path] -> Some (In_channel.with_open_bin path read_pin)
      | _ -> failwith "usage: read [pinned-native-pair]"
    in
    match ground_check pin {schemas; claim; calls; root} with
    | None -> failwith "ground Hilbert reader rejected"
    | Some (m,t) -> match encode_pair m t with
      | Some bytes -> List.iter (output_byte stdout) bytes
      | None -> failwith "unrepresentable native index"

let read_file () =
  let buf = Bytes.create 1048577 in
  let rec fill pos =
    if pos = Bytes.length buf then raise (Limit "MMB exceeds 1 MiB");
    let n = input stdin buf pos (Bytes.length buf - pos) in
    if n = 0 then pos else fill (pos+n)
  in
  let n = fill 0 in
  match read_export (List.init n (fun i -> Char.code (Bytes.get buf i))) with
  | Some wire -> List.iter (output_byte stdout) wire
  | None -> failwith "reference byte reader rejected the MMB"

let () =
  try match Array.to_list Sys.argv with
    | [_;"--read-export"] -> read_file ()
    | [_;"--export";path] -> produce path
    | _ -> consume ()
  with Failure msg -> prerr_endline msg; exit 1
     | End_of_file -> prerr_endline "truncated input"; exit 1
     | Limit msg -> prerr_endline msg; exit 2
     | Stack_overflow -> prerr_endline "extracted reader exceeded the stack"; exit 2
