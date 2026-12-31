let iter_rows symbols compute_row store_row =
  let jobs = int_of_string (Sys.getenv "JOBS") in
  let path worker = Printf.sprintf "rows-%d.bin" worker in
  let workers = Array.init jobs (fun worker ->
    match Unix.fork () with
    | 0 ->
      let output = open_out_bin (path worker) in
      List.iteri (fun i symbol ->
        if i mod jobs = worker then Marshal.to_channel output (compute_row symbol) []
      ) symbols;
      close_out output;
      Unix._exit 0
    | pid -> pid)
  in
  let statuses = Array.map (fun pid -> snd (Unix.waitpid [] pid)) workers in
  if Array.exists ((<>) (Unix.WEXITED 0)) statuses then failwith "row evaluation failed";
  let inputs = Array.init jobs (fun worker -> open_in_bin (path worker)) in
  List.iteri (fun i symbol -> store_row symbol (Marshal.from_channel inputs.(i mod jobs))) symbols;
  Array.iteri (fun worker input -> close_in input; Sys.remove (path worker)) inputs

let tabulate (type key) (symbol_eq : key -> key -> bool) symbols compute_row =
  let module Rows = Hashtbl.Make(struct
    type t = key
    let equal = symbol_eq
    let hash symbol = Hashtbl.hash_param 400 1000 symbol
  end) in
  let rows = Rows.create (List.length symbols) in
  iter_rows symbols compute_row (fun symbol row ->
    if not (Rows.mem rows symbol) then Rows.add rows symbol row);
  fun symbol ->
    match Rows.find_opt rows symbol with
    | Some row -> row
    | None -> compute_row symbol
