open Extracted
open Stdlib
let dump file spec =
  let out = open_out file in
  let write fmt = Printf.fprintf out fmt in
  let sep f xs = List.iteri (fun i x -> if i > 0 then write ","; f x) xs in
  let ids = Hashtbl.create 4096 in
  let symbols = List.filter (fun t ->
    if Hashtbl.mem ids t then false else
    (Hashtbl.add ids t (Hashtbl.length ids); true)) spec.inet_tags in
  let id = Hashtbl.find ids in
  let positive_tags, negative_tags = List.partition spec.inet_is_positive symbols in
  Printf.eprintf "%s: %d positive, %d negative, %d candidate pairs\n%!"
    file (List.length positive_tags) (List.length negative_tags) (List.length positive_tags * List.length negative_tags);
  List.iter (fun t -> write "[\"tag\",%d,%b,%d]\n"
    (id t) (spec.inet_is_positive t) (spec.inet_degree t)) symbols;
  let rec term = function
    | Var i -> write "%d" i
    | Node (s, xs) ->
      if spec.inet_degree s <> List.length xs then failwith "bad arity";
      write "[%d,[" (id s); sep term xs; write "]]"
  in
  let eq (x,y) = write "["; term x; write ","; term y; write "]" in
  let net (eqs,limit) = write "%d,[" limit; sep eq eqs; write "]]\n" in
  List.iter (fun b -> write "[\"output\",%b," b; net (spec.inet_verdict b)) [false;true];
  List.iter (fun bits ->
    write "[\"input\",\"%s\"," bits;
    net (spec.inet_input_graph (List.map ((=) '1') (List.of_seq (String.to_seq bits)))))
    ["";"0";"1";"10";"001011";"11010001"];
  let rule_count = ref 0 in
  List.iter (fun p ->
    let lookup = spec.inet_interaction p in
    List.iter (fun n ->
      match lookup n with
      | None -> ()
      | Some graph ->
        incr rule_count;
        write "[\"rule\",%d,%d," (id p) (id n);
        net graph
    ) negative_tags
  ) positive_tags;
  write "[\"done\",%d,%d]\n" (List.length symbols) !rule_count;
  close_out out;
  Printf.eprintf "%s: %d rules\n%!" file !rule_count

let () =
  dump "compact_machine.raw" (export_checker false);
  dump "tree_machine.raw" (export_checker true)
