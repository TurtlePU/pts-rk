(** Construct the empty identity and each successor in an explicitly enlarged
    carrier. Both the shifted list and its scope are constructed internally. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNumericConstructors ArithmeticScopeConstructors ArithmeticPairEnvelope ArithmeticCallEnvelope
  ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticHereditaryCarrier
  ArithmeticEnvironmentShiftTotality ArithmeticEnvironmentShiftSyntax ArithmeticEnvironmentBuilderBounds ArithmeticIdentityEnvironmentSyntax.
Module ArithmeticIdentityEnvironmentConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts
  ArithmeticEnvironmentBuilderBounds.ArithmeticEnvironmentBuilderBounds ArithmeticIdentityEnvironmentSyntax.ArithmeticIdentityEnvironmentSyntax.
Definition empty G W R d T (HM:derives G (model W R d T (Succ W)))
  (CC:derives G (Le (limit Zero) W)) : derives G (certificate W T Zero).
Proof.
  eapply introduce.
  - eapply ArithmeticHereditaryConstructors.identity_empty;[exact HM|eapply transitive;[apply empty_identity_head|exact CC]].
  - eapply ArithmeticHereditaryConstructors.scope_empty;[exact HM|eapply transitive;[apply empty_scope_head|exact CC]].
Defined.
Definition from_shift G B V S U n E F
  (MS:derives G (ArithmeticCheckerFacts.model V S (Succ V)))
  (MU:derives G (model V S (Succ V) U (Succ V)))
  (CC:derives G (Le (limit B) V))
  (HN:derives G (Le n B)) (HE:derives G (Le E B))
  (HF:derives G (envelope (ArithmeticEnvironmentShiftBounds.ArithmeticEnvironmentShiftBounds.exponent B B E) F))
  (HI:derives G (fact U (Succ V) Identity [n;E]))
  (HS:derives G (fact U (Succ V) EnvShift [E;F]))
  (HC:derives G (fact U (Succ V) EnvScope [Succ n;n;F])) : derives G (certificate V U (Succ n)).
Proof.
  pose proof (output_envelope G B E F HE HF) as HB.
  assert (HV:derives G (ArithmeticCheckerFacts.fact S (Succ V) Scope [Succ n;unary TVar (nc 0)])).
  { eapply (ArithmeticScopeConstructors.leaf G true V S (Succ n) (nc 0) Zero).
    - exact MS.
    - apply ArithmeticNumericConstructors.zero;[exact MS|eapply transitive;[apply natural_zero_head|exact CC]].
    - apply successor_monotone,zero.
    - eapply transitive;[apply variable_scope_head;exact HN|exact CC]. }
  eapply introduce.
  - eapply ArithmeticHereditaryConstructors.identity_extension;[exact MU|exact HI|exact HS|].
    eapply transitive;[exact (identity_head G B n F HN HB)|exact CC].
  - eapply ArithmeticHereditaryConstructors.scope_extension;[exact MU|exact HC|exact HV|].
    eapply transitive;[exact (scope_head G B n F HN HB)|exact CC].
Defined.
Definition from_source G B R T V S U n E
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MS:derives G (ArithmeticCheckerFacts.model V S (Succ V)))
  (MT:derives G (model B R (Succ B) T (Succ B)))
  (MU:derives G (model V S (Succ V) U (Succ V)))
  (CC:derives G (Le (limit B) V))
  (HI:derives G (fact T (Succ B) Identity [n;E]))
  (HC:derives G (fact T (Succ B) EnvScope [n;n;E])) : derives G (certificate V U (Succ n)).
Proof.
  assert (HN:derives G (Le n B)) by
    (apply reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ B) (slot Identity) [n;E] 0 HI)).
  assert (HE:derives G (Le E B)) by
    (apply reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ B) (slot Identity) [n;E] 1 HI)).
  assert (HB:derives G (Le B V)) by (eapply transitive;[apply source_capacity|exact CC]).
  assert (CS:derives G (Le (ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes.limit B) V))
    by (eapply transitive;[apply shift_capacity|exact CC]).
  assert (CT:derives G (Le (ArithmeticEnvironmentShiftBounds.ArithmeticEnvironmentShiftBounds.limit B B) V))
    by (eapply transitive;[apply environment_capacity|exact CC]).
  pose proof (ArithmeticHereditaryCarrier.two_model_fact G B V B V R S T U Identity [n;E] HB HB MR MS MT MU HI) as HU.
  pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite ArithmeticCheckerFacts.model_rename in PS.
  pose proof (renaming _ _ Datatypes.S MU) as PU;rewrite model_rename in PU.
  pose proof (renaming _ _ Datatypes.S CC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (renaming _ _ Datatypes.S HN) as PN;cbn [rename_formula] in PN.
  pose proof (renaming _ _ Datatypes.S HE) as PE;cbn [rename_formula] in PE.
  pose proof (renaming _ _ Datatypes.S HU) as PH;rewrite fact_rename in PH;cbn [map] in PH.
  pose proof (ArithmeticEnvironmentShiftTotality.shift_total G B B R V S T V U n n E MR MS MT MU CS CT HC) as HV.
  eapply ex_elim;[exact HV|].
  unfold shift_formula;rewrite certificate_rename;cbn [rename_term].
  eapply from_shift;[apply under;exact PS|apply under;exact PU|apply under;exact PC|
    apply under;exact PN|apply under;exact PE| |apply under;exact PH| |].
  - eapply and_left;eapply and_right;apply here.
  - eapply and_left;eapply and_right;eapply and_right;apply here.
  - eapply and_right;eapply and_right;eapply and_right;apply here.
Defined.
Definition successor G B R T V S U n
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MS:derives G (ArithmeticCheckerFacts.model V S (Succ V)))
  (MT:derives G (model B R (Succ B) T (Succ B)))
  (MU:derives G (model V S (Succ V) U (Succ V)))
  (CC:derives G (Le (limit B) V))
  (HI:derives G (certificate B T n)) : derives G (certificate V U (Succ n)).
Proof.
  pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite ArithmeticCheckerFacts.model_rename in PS.
  pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT.
  pose proof (renaming _ _ Datatypes.S MU) as PU;rewrite model_rename in PU.
  pose proof (renaming _ _ Datatypes.S CC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  eapply ex_elim;[exact HI|].
  unfold shift_formula;rewrite certificate_rename;cbn [rename_term].
  eapply from_source;[apply under;exact PR|apply under;exact PS|apply under;exact PT|
    apply under;exact PU|apply under;exact PC| |].
  - eapply and_left;eapply and_right;apply here.
  - eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticIdentityEnvironmentConstruction.
Print Assumptions ArithmeticIdentityEnvironmentConstruction.empty.
Print Assumptions ArithmeticIdentityEnvironmentConstruction.successor.
