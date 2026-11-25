(** Positive-rank re-entry with the actual numerical profile of a binder advance. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCallSyntax ArithmeticSuccessorDeductions ArithmeticExponentLaws
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNaturalTotality
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticEnvironmentLiftBudget ArithmeticEnvironmentLiftEnvelope ArithmeticLiftedEnvironmentSyntax ArithmeticSupportedLiftResult
 ArithmeticSupportedLiftInstances ArithmeticBoundedWorkerLimits ArithmeticJointWorkerHelpers ArithmeticJointWorkerDataGuards
 ArithmeticJointWorkerData ArithmeticJointApplicationBounds ArithmeticTypedModelSyntax ArithmeticFusedTerminalEnvironment
 ArithmeticRawNormalRecoverySyntax ArithmeticFusedZeroReentry ArithmeticUniformRawReplacement ArithmeticTermTowerBounds.
From PTSrk.SelfConsistency Require Import ArithmeticBinderSkeletonLower ArithmeticBinderSkeletonSyntax ArithmeticFiniteComprehension ArithmeticPositiveBinderReplay ArithmeticPositiveBinderSplit ArithmeticFusedZeroBinderBudget.
Module ArithmeticPositiveBinderDomain.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Import ArithmeticFusedZeroBinderBudget.ArithmeticFusedZeroBinderBudget.
Definition args (B n k E t v r:term) (j:nat):=match j with 0=>B|1=>n|2=>k|3=>E|4=>t|5=>v|_=>r end.
Section Domain.
Context (G:list formula) (S N:parameters) (M h d n k E t v r:term)
 (MS:derives G (conditions S)) (MN:derives G (conditions N))
 (CN:derives G (ArithmeticFusedTerminalEnvironment.covers N S))
 (P:derives G (profile M d n k E)) (D:derives G (Le d h)) (BT:derives G (Le t M))
 (R:derives G (ArithmeticFusedZeroReentry.reserve N (data M h)))
 (SE:derives G (ArithmeticTypedEnvironmentSyntax.scoped S n k E))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment S n E))
 (ST:derives G (fact (syntax_table S) (Succ (syntax_bound S)) Scope [k;t]))
 (BR:derives G (Le r (ArithmeticUniformRawReplacement.size (data M h))))
 (H:derives G (ArithmeticTypedEnvironmentSyntax.replaced S r n E t v)).
Let input:=args (data M h) n k E t v r.
Definition request : derives G (ArithmeticPositiveBinderReplay.request S N input).
Proof.
 apply and_intro;[exact MS|apply and_intro;[exact MN|apply and_intro]].
 - apply and_intro;[exact (original_model G S MS)|apply and_intro;[exact (worker_model G S MS)|]].
   apply and_intro;[exact SE|apply and_intro;[exact ST|exact (fields G M h d n k E t P D BT)]].
 - apply and_intro;[exact R|apply and_intro;[eapply and_left;exact CN|]].
   apply and_intro;[eapply and_left;eapply and_right;exact CN|apply and_intro;assumption].
Defined.
Theorem zero_observed z (Z:derives G (ArithmeticTypedEnvironmentSyntax.replaced S Zero n E t z)):
 derives G (ArithmeticTypedEnvironmentSyntax.replaced N r n E t v).
Proof. eapply and_right;exact (ArithmeticPositiveBinderSplit.from_rank_zero G S N input z request NE Z). Qed.
Theorem skeleton X (K:derives G (ArithmeticBinderSkeletonSyntax.closed (worker_bound S) X)) (U:derives G (ArithmeticFiniteComprehension.member X t)):
 derives G (ArithmeticTypedEnvironmentSyntax.replaced N r n E t v).
Proof. exact (zero_observed v (ArithmeticBinderSkeletonLower.lower G S X t r n E v MS K U H)). Qed.
End Domain.
End ArithmeticPositiveBinderDomain.
Print Assumptions ArithmeticPositiveBinderDomain.skeleton.
