(** Optional OCaml indexes for the two finite, first-order alphabets.
    Import this file only for extraction. No proof imports these directives.
    For instance, extract [RadixPhysicalVerification.compiled] and keep
    its [net] and [alphabet] together for the lifetime of the checker.

    Symbols contain only constructor data. Structural equality therefore
    implements the catalog decision procedure. The key table still uses
    the supplied decision procedure, including exact graph equality.
    Hash collisions never determine a merge. *)
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
From PTSrk.ExplicitPTS.research Require RadixPhysicalVerification
  RadixMinimize RadixPartitionRefinement.

Extract Constant RadixPhysicalVerification.symbol_eq => "(fun _ _ -> (=))".

(** Accelerate just the association-list lookup. All row construction,
    key construction, splitting and stopping still come from Rocq. *)
Extract Constant RadixPartitionRefinement.index =>
"(fun (type k) (equal : k -> k -> bool) entries ->
  let module Keys = Hashtbl.Make(struct
    type t = k
    let hash x = Hashtbl.hash_param 400 1000 x
    let equal = equal
  end) in
  let table = Keys.create (List.length entries) in
  List.iter (fun (k,v) ->
    if not (Keys.mem table k) then Keys.add table k v) entries;
  Keys.find_opt table)".
