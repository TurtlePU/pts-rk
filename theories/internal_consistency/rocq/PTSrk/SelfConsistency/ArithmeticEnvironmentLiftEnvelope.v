(** A full original binder lift consumes three affine pairing levels in
    the exponent, uniformly in the worker carrier and the environment shape. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticTreeCodes
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticQuoteSlack ArithmeticPolynomialShiftEnvelope ArithmeticEnvironmentShiftPolynomial
 ArithmeticEnvironmentLiftBudget ArithmeticLiftedEnvironmentSyntax.
Module ArithmeticEnvironmentLiftEnvelope.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Definition literal_lift G e E F (HE:derives G (Le (numeral 5) e))
 (HF:derives G (Le F (Mul E E))) (HX:derives G (envelope e E)) :
 derives G (envelope (level 3 e) (ArithmeticLiftedEnvironmentSyntax.lifted F)).
Proof.
 unfold ArithmeticLiftedEnvironmentSyntax.lifted,binary,unary.
 apply pair_envelope.
 - apply ArithmeticQuoteSlack.literal;[cbn [tag_number];lia|].
   eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact HE|].
   eapply transitive;[unfold next;apply ArithmeticAdditionCancellation.extend_right|apply next_increases].
 - apply pair_envelope.
   + eapply ArithmeticPolynomialShiftEnvelope.below;[exact HF|apply ArithmeticPolynomialShiftEnvelope.square;exact HX].
   + apply pair_envelope;apply small_literal;try exact HE;cbn [tag_number];lia.
Defined.
Definition step G B W R T e d E F
 (MR:derives G (model B R (Succ B)))
 (MW:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (HS:derives G (ArithmeticHereditaryFacts.fact T (Succ W) ArithmeticHereditaryProgram.EnvShift [E;F]))
 (HE:derives G (ArithmeticEnvironmentLiftBudget.result e d E)) :
 derives G (ArithmeticEnvironmentLiftBudget.result e (Succ d) (ArithmeticLiftedEnvironmentSyntax.lifted F)).
Proof.
 eapply enlarge;[apply ArithmeticEnvironmentLiftBudget.step_budget|].
 eapply literal_lift;[apply ArithmeticEnvironmentLiftBudget.small|
 exact (ArithmeticEnvironmentShiftPolynomial.bound G B W R T E F MR MW HS)|exact HE].
Defined.
Definition equal G e d t u (HT:derives G (Eq t u))
 (HE:derives G (ArithmeticEnvironmentLiftBudget.result e d t)) : derives G (ArithmeticEnvironmentLiftBudget.result e d u).
Proof. eapply left_equality;[apply addition_left;exact HT|exact HE]. Defined.
End ArithmeticEnvironmentLiftEnvelope.
Print Assumptions ArithmeticEnvironmentLiftEnvelope.step.
