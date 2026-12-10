From Stdlib Require Import Lists.List NArith.NArith.
From PTSrk.Combinatory Require Import MM0FiniteSignature MM0FiniteAxioms MM0SyntaxSoundness.
From PTSrk.MM0Compiler.Binary Require Import Symbols Raw.
From PTSrk.MM0Compiler.Binary Require RawRules.
Import ListNotations MM0FiniteSignature MM0FiniteAxioms MM0SyntaxSoundness.

Fixpoint interpret (rho : nat -> Expr) t : option meaning :=
  match t with
  | param i => Some (object (rho i))
  | node id xs =>
    let fix args xs := match xs with [] => Some [] | x::rest =>
      match interpret rho x, args rest with Some (object e),Some es => Some (e::es)
                                          | _,_ => None end end in
    match args xs with Some es => Symbols.make id es | None => None end end.

Definition agrees name rule :=
  let r := axiom_rule name in
  Raw.parameters rule = length (variables r) /\ forall rho,
  map (interpret rho) (Raw.assumptions rule) =
    map (fun a => Some (judgment (substitute_atom rho a))) (premises r) /\
  interpret rho (Raw.result rule) = Some (judgment (substitute_atom rho (conclusion r))).

(** All 55 statements in physical order, with an arbitrary simultaneous
    substitution. Forall2 also checks both table lengths. *)
Theorem rules : Forall2 agrees all_axioms RawRules.rules.
Proof.
  repeat constructor; intros; split; reflexivity.
Qed.

Definition def_agrees id :=
  match RawRules.definition id with
  | Some t => forall rho, interpret rho t =
      Symbols.make id (map rho (seq 0 (length (Symbols.inputs id))))
  | None => True end.

Theorem definitions : Forall def_agrees (map N.of_nat (seq 0 36)).
Proof. repeat constructor; intros; reflexivity. Qed.

Print Assumptions rules.
Print Assumptions definitions.
