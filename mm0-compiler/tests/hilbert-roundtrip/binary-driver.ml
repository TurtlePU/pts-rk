(* Test harness around the extracted reference. Allocation limits match the
   stripped file profile. Only the archived foreign body is sliced by Node. *)
open Binary

let input path =
  In_channel.with_open_bin path (fun ic ->
    let n = In_channel.length ic in
    if n > 1048576L then failwith "oversized file";
    let s = really_input_string ic (Int64.to_int n) in
    List.init (String.length s) (fun i -> Char.code s.[i]))
let output path bytes =
  Out_channel.with_open_bin path (fun oc -> List.iter (output_byte oc) bytes)
let need = function Some x -> x | None -> failwith "refused"

let () =
  try match Array.to_list Sys.argv with
  | [_; "emit"; n; path] ->
      let i = int_of_string n in
      let order, file = need (export_fixture i) in
      if i <> 5 && exact_fixture i <> Some file then failwith "different numbered rows";
      output path file;
      print_endline (String.concat "," (List.map string_of_int order))
  | [_; "pointer"; n; path] -> output path (need (pointer_file (n = "fresh")))
  | [_; "wrap"; n; path; dest] ->
      let m,a = need (read_ground None (fixture (int_of_string n))) in
      output dest (need (make_file m a (need (read_ops (input path)))))
  | [_; "check"; n; path] ->
      let p = fixture (int_of_string n) in
      let bytes = input path in
      let m,a = need (check_bytes (Some p.claim) bytes) in
      if read_ground None p <> Some (m,a) then failwith "unexpected native pair";
      let actual = need (inspect_bytes bytes) in
      Printf.printf "%d rows, root %d\n" (List.length actual.calls) actual.root
  | _ -> failwith "expected emit, pointer, wrap, or check"
  with Failure message -> prerr_endline message; exit 1
