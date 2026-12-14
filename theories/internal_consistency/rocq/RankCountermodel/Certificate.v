(** The actual unrestricted schema instance, closed by two generalizations. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert Theories ProofCode.
From Uniform Require Selector.
From UniformLogic Require Branch.
From UniformEmpty Require Carrier.
From HierarchyTest Require Names Language.
Import FirstOrder FunctionalSyntax.
Module H := Hw.Syntax.
Definition law := Theories.hierarchy_formula (H.Var 0) (H.Var 1).
Definition claim := H.All (H.All law).
Definition lines := Hilbert.gen_certificate (Hilbert.gen_certificate
 (Hilbert.ax_certificate (Theories.HV (H.Var 0) (H.Var 1)) law) law) (H.All law).
Theorem accepted : Theories.check_proof Theories.TH lines claim = true /\
 ProofCode.check_code_for Theories.TH claim
  (ProofCode.encode_packet_code (ProofCode.Packet Theories.TH claim lines)) = true.
Proof. split;[reflexivity|rewrite ProofCode.check_code_encode;reflexivity]. Qed.

Local Abbreviation v0 := (variable fzero).
Local Abbreviation v1 := (variable (fsucc fzero)).
Definition stopped : formula 0 := existential (conjunction (Selector.boundary v0)
 (existential (conjunction (Selector.level v1 v0) (Language.sentence (Carrier.segment v0) claim)))).
Definition translated := Branch.choose Selector.finite_branch stopped
 (conjunction Selector.closed_branch (Names.sentence claim)).
Print Assumptions accepted.
