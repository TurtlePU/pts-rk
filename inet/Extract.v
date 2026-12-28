From Stdlib Require Import Lists.List Extraction ExtrOcamlBasic ExtrOcamlNatInt.
From PTSrk.ExplicitPTS Require Import RAMPortGraph.
From PTSrk.ExplicitPTS.research Require RadixPhysicalVerification
  RadixMinimizeExtraction RadixPartitionRefinement.

Definition connections (L : Set) := list (term L nat * term L nat).
Fixpoint number_connections {L A : Set} (g : graph L A) (env : A -> nat) (next_slot : nat)
    : connections L * nat :=
  match g in graph _ X return (X -> nat) -> connections L * nat with
  | empty => fun _ => (nil, next_slot)
  | equation x y => fun f =>
      let rename := sub_term (fun i => @var L nat (f i)) in
      (cons (rename x, rename y) nil, next_slot)
  | beside l r => fun f =>
      let '(xs, n) := number_connections l f next_slot in
      let '(ys, m) := number_connections r f n in (xs ++ ys, m)
  | fresh h => fun f =>
      number_connections h (fun i => match i with None => next_slot | Some j => f j end) (S next_slot)
  end env.

Record export_spec (L : Set) := {
  inet_tags : list L;
  inet_is_positive : L -> bool;
  inet_degree : L -> nat;
  inet_interaction : L -> L -> option (connections L * nat);
  inet_input_graph : list bool -> connections L * nat;
  inet_verdict : bool -> connections L * nat
}.

Definition export_machine (M : RadixPhysicalVerification.machine)
    (ls : list (RadixPhysicalVerification.symbol M)) :=
  let ar := RadixPhysicalVerification.arity M in
  {| inet_tags := ls;
     inet_is_positive := RadixPhysicalVerification.polarity M;
     inet_degree := ar;
     inet_interaction := fun p n => option_map
       (fun g => number_connections g (fun i : nat => i) (ar p + ar n))
       (RadixPhysicalVerification.rules M p n);
     inet_input_graph := fun bits => number_connections (RadixPhysicalVerification.input M bits) (fun _ => 0) 1;
     inet_verdict := fun z => number_connections (RadixPhysicalVerification.output M z) (fun _ => 0) 1 |}.

Definition export_checker (tree_mode : bool) :=
  let compilation := RadixPhysicalVerification.compiled tree_mode 1 in
  export_machine (RadixPhysicalVerification.net compilation)
                 (RadixPhysicalVerification.alphabet compilation).

Extraction Language OCaml.
Extract Constant RadixPartitionRefinement.memo => "Row_cache.tabulate".
Extraction "Extracted.ml" export_checker.
