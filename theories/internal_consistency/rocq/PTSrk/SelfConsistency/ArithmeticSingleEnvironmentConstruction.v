(** Construct the scoped cutoff-zero environment used by beta reduction.
    Its identity witness comes from the supplied tower, not a success premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts
  ArithmeticHereditaryCarrier ArithmeticHereditaryConstructors ArithmeticIdentityEnvironmentSyntax ArithmeticIdentityEnvironmentExport
  ArithmeticTowerSyntax ArithmeticIdentityCapacity ArithmeticSingleEnvironmentSyntax ArithmeticSingleEnvironmentBounds.
Module ArithmeticSingleEnvironmentConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts
  ArithmeticTowerSyntax.ArithmeticTowerSyntax ArithmeticIdentityCapacity.ArithmeticIdentityCapacity
  ArithmeticSingleEnvironmentSyntax.ArithmeticSingleEnvironmentSyntax ArithmeticSingleEnvironmentBounds.ArithmeticSingleEnvironmentBounds.
Definition from_identity_witness G B W R T U n u E
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MT:derives G (model B R (Succ B) T (Succ B)))
  (MU:derives G (model W R (Succ B) U (Succ W)))
  (CW:derives G (Le (limit B) W))
  (HI:derives G (fact T (Succ B) Identity [n;E]))
  (HE:derives G (fact T (Succ B) EnvScope [n;n;E]))
  (HU:derives G (ArithmeticCheckerFacts.fact R (Succ B) Scope [n;u])) : derives G (certificate W U n u).
Proof.
  assert (BN:derives G (Le n B)) by (apply reflects;exact (field_bound G R (Succ B) Scope [n;u] 0 HU)).
  assert (BU:derives G (Le u B)) by (apply reflects;exact (field_bound G R (Succ B) Scope [n;u] 1 HU)).
  assert (BE:derives G (Le E B)) by (apply reflects;exact (field_bound G T (Succ B) (slot Identity) [n;E] 1 HI)).
  assert (BW:derives G (Le B W)) by (eapply transitive;[apply source_capacity|exact CW]).
  assert (PI:derives G (fact U (Succ W) Identity [n;E])) by
    (eapply ArithmeticHereditaryCarrier.two_model_fact;
      [exact BW|apply reflexive|exact MR|exact MR|exact MT|exact MU|exact HI]).
  assert (PE:derives G (fact U (Succ W) EnvScope [n;n;E])) by
    (eapply ArithmeticHereditaryCarrier.two_model_fact;
      [exact BW|apply reflexive|exact MR|exact MR|exact MT|exact MU|exact HE]).
  eapply introduce.
  - eapply ArithmeticHereditaryConstructors.push_zero;[exact MU|exact PI|].
    exact (push_bound G B W n u E BN BU BE CW).
  - eapply ArithmeticHereditaryConstructors.scope_extension;[exact MU|exact PE|exact HU|].
    exact (scope_bound G B W n u E BN BU BE CW).
Defined.
Definition from_identity G B W R T U n u
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MT:derives G (model B R (Succ B) T (Succ B)))
  (MU:derives G (model W R (Succ B) U (Succ W)))
  (CW:derives G (Le (limit B) W))
  (HI:derives G (ArithmeticIdentityEnvironmentSyntax.certificate B T n))
  (HU:derives G (ArithmeticCheckerFacts.fact R (Succ B) Scope [n;u])) : derives G (certificate W U n u).
Proof.
  pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT.
  pose proof (renaming _ _ Datatypes.S MU) as PU;rewrite model_rename in PU.
  pose proof (renaming _ _ Datatypes.S CW) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (renaming _ _ Datatypes.S HU) as PS;rewrite ArithmeticCheckerFacts.fact_rename in PS;cbn [map] in PS.
  eapply ex_elim;[exact HI|].
  unfold shift_formula;rewrite certificate_rename.
  eapply from_identity_witness;
    [apply under;exact PR|apply under;exact PT|apply under;exact PU|apply under;exact PC|
     eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here|apply under;exact PS].
Defined.
Definition from_tower G h M b Q n A B W R T U u
  (HS:derives G (segment h M b Q)) (HN:derives G (Le (address n) h))
  (HD:derives G (entry Q b n A)) (CA:derives G (Le A B))
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MT:derives G (model B R (Succ B) T (Succ B)))
  (MU:derives G (model W R (Succ B) U (Succ W)))
  (CW:derives G (Le (limit B) W))
  (HU:derives G (ArithmeticCheckerFacts.fact R (Succ B) Scope [n;u])) : derives G (certificate W U n u).
Proof.
  eapply from_identity;[exact MR|exact MT|exact MU|exact CW| |exact HU].
  exact (ArithmeticIdentityEnvironmentExport.supplied_identity G h M b Q n A B B R T HS HN HD MR MT CA CA).
Defined.
End ArithmeticSingleEnvironmentConstruction.
Print Assumptions ArithmeticSingleEnvironmentConstruction.from_identity.
Print Assumptions ArithmeticSingleEnvironmentConstruction.from_tower.
