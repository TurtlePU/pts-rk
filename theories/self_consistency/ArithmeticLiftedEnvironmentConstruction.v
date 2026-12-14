(** Construct scoped binder lifts with actual Shift and original Scope facts. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticExponentLaws
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNumericConstructors ArithmeticScopeConstructors ArithmeticPairEnvelope ArithmeticCallEnvelope
  ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticEnvironmentShiftTotality
  ArithmeticEnvironmentShiftBounds ArithmeticEnvironmentBuilderBounds ArithmeticLiftedEnvironmentSyntax.
Module ArithmeticLiftedEnvironmentConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts
  ArithmeticEnvironmentBuilderBounds.ArithmeticEnvironmentBuilderBounds ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax.
Definition scope_head G B n k F (HN:derives G (Le n B)) (HK:derives G (Le k B))
  (HF:derives G (envelope (exponent B) F)) : derives G (Le (query EnvScope [Succ n;Succ k;lifted F]) (limit B)).
Proof.
  eapply transitive;[apply (ArithmeticCallEnvelope.call_bound G (level 3 (exponent B)))|].
  - eapply transitive;[apply small|apply level_increases].
  - split;[eapply enlarge;[apply level_increases|apply successor_envelope;exact HN]|].
    split;[eapply enlarge;[apply level_increases|apply successor_envelope;exact HK]|
      split;[apply extended_envelope;exact HF|exact tt]].
  - apply ArithmeticExponentLaws.monotone;exact (level_increases 1 G (level 7 (exponent B))).
Defined.
Definition from_shift G B V S U n k E F
  (MS:derives G (ArithmeticCheckerFacts.model V S (Succ V)))
  (MU:derives G (model V S (Succ V) U (Succ V)))
  (CC:derives G (Le (limit B) V))
  (HN:derives G (Le n B)) (HK:derives G (Le k B)) (HE:derives G (Le E B))
  (HF:derives G (envelope (ArithmeticEnvironmentShiftBounds.exponent B B E) F))
  (HS:derives G (fact U (Succ V) EnvShift [E;F]))
  (HC:derives G (fact U (Succ V) EnvScope [Succ n;k;F])) : derives G (certificate V U n k E).
Proof.
  pose proof (output_envelope G B E F HE HF) as HB.
  assert (HV:derives G (ArithmeticCheckerFacts.fact S (Succ V) Scope [Succ n;unary TVar (nc 0)])).
  { eapply (ArithmeticScopeConstructors.leaf G true V S (Succ n) (nc 0) Zero).
    - exact MS.
    - apply ArithmeticNumericConstructors.zero;[exact MS|eapply transitive;[apply natural_zero_head|exact CC]].
    - apply successor_monotone,zero.
    - eapply transitive;[apply variable_scope_head;exact HN|exact CC]. }
  eapply introduce;[exact HS|].
  eapply ArithmeticHereditaryConstructors.scope_extension;[exact MU|exact HC|exact HV|].
  eapply transitive;[exact (scope_head G B n k F HN HK HB)|exact CC].
Defined.
Definition lift_scoped G B R T V S U n k E
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MS:derives G (ArithmeticCheckerFacts.model V S (Succ V)))
  (MT:derives G (model B R (Succ B) T (Succ B)))
  (MU:derives G (model V S (Succ V) U (Succ V)))
  (CC:derives G (Le (limit B) V))
  (HC:derives G (fact T (Succ B) EnvScope [n;k;E])) : derives G (certificate V U n k E).
Proof.
  assert (HN:derives G (Le n B)) by (apply reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ B) (slot EnvScope) [n;k;E] 0 HC)).
  assert (HK:derives G (Le k B)) by (apply reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ B) (slot EnvScope) [n;k;E] 1 HC)).
  assert (HE:derives G (Le E B)) by (apply reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ B) (slot EnvScope) [n;k;E] 2 HC)).
  assert (CS:derives G (Le (ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes.limit B) V)) by
    (eapply transitive;[apply shift_capacity|exact CC]).
  assert (CT:derives G (Le (ArithmeticEnvironmentShiftBounds.limit B B) V)) by
    (eapply transitive;[apply environment_capacity|exact CC]).
  pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite ArithmeticCheckerFacts.model_rename in PS.
  pose proof (renaming _ _ Datatypes.S MU) as PU;rewrite model_rename in PU.
  pose proof (renaming _ _ Datatypes.S CC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (renaming _ _ Datatypes.S HN) as PN;cbn [rename_formula] in PN.
  pose proof (renaming _ _ Datatypes.S HK) as PK;cbn [rename_formula] in PK.
  pose proof (renaming _ _ Datatypes.S HE) as PE;cbn [rename_formula] in PE.
  pose proof (ArithmeticEnvironmentShiftTotality.shift_total G B B R V S T V U n k E MR MS MT MU CS CT HC) as HV.
  eapply ex_elim;[exact HV|].
  unfold shift_formula;rewrite certificate_rename.
  eapply from_shift;
    [apply under;exact PS|apply under;exact PU|apply under;exact PC|apply under;exact PN|apply under;exact PK|
     apply under;exact PE|eapply and_left;eapply and_right;apply here|
     eapply and_left;eapply and_right;eapply and_right;apply here|eapply and_right;eapply and_right;eapply and_right;apply here].
Defined.
End ArithmeticLiftedEnvironmentConstruction.
Print Assumptions ArithmeticLiftedEnvironmentConstruction.lift_scoped.
