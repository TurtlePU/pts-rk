(** Empty and extension shift constructions share one fixed source-dependent
    carrier. The actual original output Scope is derived from Shift. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticPairEnvelope
  ArithmeticShiftEnvelopes ArithmeticShiftEnvelopeAgreement ArithmeticShiftOutputScope
  ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors
  ArithmeticEnvironmentShiftBounds ArithmeticEnvironmentShiftSyntax.
Module ArithmeticEnvironmentShiftConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticPairEnvelope.ArithmeticPairEnvelope
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts
  ArithmeticEnvironmentShiftBounds.ArithmeticEnvironmentShiftBounds ArithmeticEnvironmentShiftSyntax.ArithmeticEnvironmentShiftSyntax.
Definition empty G B W V S Z U n (MT:derives G (model Z S (Succ V) U (Succ Z)))
  (CT:derives G (Le (limit B W) Z)) (HN:derives G (Le n W)) (HE:derives G (Le (atom GEmpty) W)) :
  derives G (certificate B W Z U n Zero (atom GEmpty)).
Proof.
  pose proof (empty_envelope G B W) as HB.
  eapply introduce;[exact HB| |].
  - apply (ArithmeticHereditaryConstructors.shift_empty G Z S (Succ V) U MT).
    eapply transitive;[eapply shift_head;[apply source_field;exact HE|exact HB]|exact CT].
  - apply (ArithmeticHereditaryConstructors.scope_empty G Z S (Succ V) U (Succ n) MT).
    eapply transitive;[eapply scope_head;[apply source_field;exact HE|apply source_successor;exact HN|apply zero|exact HB]|exact CT].
Defined.
Definition extension G B W R V S Z U n k E a F u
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
  (HA:derives G (ArithmeticCheckerFacts.fact R (Succ B) Scope [n;a]))
  (HS:derives G (ArithmeticCheckerFacts.fact S (Succ V) Shift [Zero;a;u])) :
  derives G (certificate B W Z U n (Succ k) (binary GExtend E a)).
Proof.
  pose proof (ArithmeticShiftEnvelopeAgreement.output_bound G B R V S n Zero a u MR MS CS (zero G n) HA HS) as HV.
  pose proof (extended_envelope G B W n E a F u (source_field G B W n HN) HB HV) as HF.
  eapply introduce;[exact HF| |].
  - eapply ArithmeticHereditaryConstructors.shift_extension;[exact MT|exact HP|exact HS|].
    eapply transitive;[eapply shift_head;[apply source_field;exact HE|exact HF]|exact CT].
  - eapply ArithmeticHereditaryConstructors.scope_extension;[exact MT|exact HC| |].
    + exact (ArithmeticShiftOutputScope.output_scope G B R V S n Zero a u MR MS CS (zero G n) HA HS).
    + eapply transitive;[eapply scope_head;[apply source_field;exact HE|apply source_successor;exact HN|
        apply source_field;exact HK|exact HF]|exact CT].
Defined.
End ArithmeticEnvironmentShiftConstruction.
Print Assumptions ArithmeticEnvironmentShiftConstruction.empty.
Print Assumptions ArithmeticEnvironmentShiftConstruction.extension.
