(** Construct both witnesses of an environment extension: the parent
    output by induction and the new value by original Shift totality. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticBinaryConstructors ArithmeticShiftEnvelopes ArithmeticShiftTotality ArithmeticShiftOutputSyntax ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticEnvironmentShiftBounds ArithmeticEnvironmentShiftSyntax ArithmeticEnvironmentShiftConstruction.
Module ArithmeticEnvironmentShiftWitnesses.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticEnvironmentShiftBounds.ArithmeticEnvironmentShiftBounds ArithmeticEnvironmentShiftSyntax.ArithmeticEnvironmentShiftSyntax.
Definition from_parent G B W R V S Z U n k E a F
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MS:derives G (ArithmeticCheckerFacts.model V S (Succ V)))
  (MT:derives G (model Z S (Succ V) U (Succ Z)))
  (CS:derives G (Le (ArithmeticShiftEnvelopes.limit B) V))
  (CT:derives G (Le (limit B W) Z))
  (HN:derives G (Le n W)) (HK:derives G (Le (Succ k) W))
  (HE:derives G (Le (binary GExtend E a) W))
  (HB:derives G (envelope (exponent B W E) F))
  (HP:derives G (fact U (Succ Z) EnvShift [E;F]))
  (HC:derives G (fact U (Succ Z) EnvScope [Succ n;k;F]))
  (HA:derives G (ArithmeticCheckerFacts.fact R (Succ B) Scope [n;a])) :
  derives G (certificate B W Z U n (Succ k) (binary GExtend E a)).
Proof.
  pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite ArithmeticCheckerFacts.model_rename in PS.
  pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT.
  pose proof (renaming _ _ Datatypes.S CS) as PCS;cbn [rename_formula] in PCS;rewrite ArithmeticShiftEnvelopes.limit_rename in PCS.
  pose proof (renaming _ _ Datatypes.S CT) as PCT;cbn [rename_formula] in PCT;rewrite limit_rename in PCT.
  pose proof (renaming _ _ Datatypes.S HN) as PN;cbn [rename_formula] in PN.
  pose proof (renaming _ _ Datatypes.S HK) as PK;cbn [rename_formula rename_term] in PK.
  pose proof (renaming _ _ Datatypes.S HE) as PE;cbn [rename_formula] in PE;rewrite binary_rename in PE.
  pose proof (renaming _ _ Datatypes.S HA) as PA;rewrite ArithmeticCheckerFacts.fact_rename in PA;cbn [map] in PA.
  pose proof (renaming _ _ Datatypes.S HB) as PB;rewrite envelope_rename,exponent_rename in PB.
  pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite fact_rename in PP;cbn [map] in PP.
  pose proof (renaming _ _ Datatypes.S HC) as PC;rewrite fact_rename in PC;cbn [map rename_term] in PC.
  pose proof (ArithmeticShiftTotality.shift_total G B R V S n Zero a MR MS CS (zero G n) HA) as HV.
  eapply ex_elim;[exact HV|].
  unfold shift_formula;rewrite certificate_rename;cbn [rename_term];rewrite binary_rename.
  eapply ArithmeticEnvironmentShiftConstruction.extension;
    [relax PR|relax PS|relax PT|relax PCS|relax PCT|relax PN|relax PK|relax PE|relax PB|relax PP|relax PC|relax PA|].
  eapply and_right;eapply and_right;apply here.
Defined.
Definition extension G B W R V S Z U n k E a
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MS:derives G (ArithmeticCheckerFacts.model V S (Succ V)))
  (MT:derives G (model Z S (Succ V) U (Succ Z)))
  (CS:derives G (Le (ArithmeticShiftEnvelopes.limit B) V))
  (CT:derives G (Le (limit B W) Z))
  (HN:derives G (Le n W)) (HK:derives G (Le (Succ k) W))
  (HE:derives G (Le (binary GExtend E a) W))
  (HP:derives G (certificate B W Z U n k E))
  (HA:derives G (ArithmeticCheckerFacts.fact R (Succ B) Scope [n;a])) :
  derives G (certificate B W Z U n (Succ k) (binary GExtend E a)).
Proof.
  pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite ArithmeticCheckerFacts.model_rename in PS.
  pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT.
  pose proof (renaming _ _ Datatypes.S CS) as PCS;cbn [rename_formula] in PCS;rewrite ArithmeticShiftEnvelopes.limit_rename in PCS.
  pose proof (renaming _ _ Datatypes.S CT) as PCT;cbn [rename_formula] in PCT;rewrite limit_rename in PCT.
  pose proof (renaming _ _ Datatypes.S HN) as PN;cbn [rename_formula] in PN.
  pose proof (renaming _ _ Datatypes.S HK) as PK;cbn [rename_formula rename_term] in PK.
  pose proof (renaming _ _ Datatypes.S HE) as PE;cbn [rename_formula] in PE;rewrite binary_rename in PE.
  pose proof (renaming _ _ Datatypes.S HA) as PA;rewrite ArithmeticCheckerFacts.fact_rename in PA;cbn [map] in PA.
  eapply ex_elim;[exact HP|].
  unfold shift_formula;rewrite certificate_rename;cbn [rename_term];rewrite binary_rename.
  eapply from_parent;
    [relax PR|relax PS|relax PT|relax PCS|relax PCT|relax PN|relax PK|relax PE| | | |relax PA].
  - eapply and_left;eapply and_right;apply here.
  - eapply and_left;eapply and_right;eapply and_right;apply here.
  - eapply and_right;eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticEnvironmentShiftWitnesses.
Print Assumptions ArithmeticEnvironmentShiftWitnesses.from_parent.
Print Assumptions ArithmeticEnvironmentShiftWitnesses.extension.
