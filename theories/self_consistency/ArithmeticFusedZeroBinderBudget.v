(** The rank-zero binder re-entry reserve is paid once at initialization.
    The three actual inputs that grow under a binder are its two scopes
    and the lifted environment. Their clock is independent of each newly
    constructed worker, so larger observer tables do not feed it back. *)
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
Module ArithmeticFusedZeroBinderBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Definition data M h:=Add (Add M h)
 (Exp (ArithmeticEnvironmentLiftBudget.budget (ArithmeticNumericEnvelopes.ambient M) h)).
Definition profile M d n k E:=And (Le n (Add M d)) (And (Le k (Add M d))
 (ArithmeticEnvironmentLiftBudget.result (ArithmeticNumericEnvelopes.ambient M) d E)).
Definition seed M h:=let A:=data M h in Add (ArithmeticFusedZeroReentry.size A)
 (Add (ArithmeticJointApplicationBounds.limit (ArithmeticFusedZeroReentry.size A))
 (ArithmeticRawNormalRecoverySyntax.limit (ArithmeticFusedZeroReentry.scope_limit A))).
Definition initial G M n k E (BN:derives G (Le n M)) (BK:derives G (Le k M)) (BE:derives G (Le E M)) :
 derives G (profile M Zero n k E).
Proof. apply and_intro;[eapply transitive;[exact BN|apply ArithmeticAdditionCancellation.extend_right]|].
 apply and_intro;[eapply transitive;[exact BK|apply ArithmeticAdditionCancellation.extend_right]|].
 eapply ArithmeticEnvironmentLiftBudget.initial;eapply transitive;
 [apply ArithmeticAdditionOrder.left_monotone;exact BE|apply ArithmeticNumericEnvelopes.value_envelope]. Defined.
Definition next G N M d n k E F (MN:derives G (conditions N))
 (SH:derives G (ArithmeticSupportedLiftResult.shifted N E F)) (P:derives G (profile M d n k E)):
 derives G (profile M (Succ d) (Succ n) (Succ k) (ArithmeticLiftedEnvironmentSyntax.lifted F)).
Proof.
 apply and_intro.
 - eapply right_equality;[apply symmetry;apply arithmetic,addition_successor|].
   apply ArithmeticSuccessorDeductions.successor_monotone;eapply and_left;exact P.
 - apply and_intro.
   + eapply right_equality;[apply symmetry;apply arithmetic,addition_successor|].
     apply ArithmeticSuccessorDeductions.successor_monotone;eapply and_left;eapply and_right;exact P.
   + eapply ArithmeticEnvironmentLiftEnvelope.step;
     [exact (original_model G N MN)|exact (worker_model G N MN)|exact SH|do 2 eapply and_right;exact P].
Defined.
Definition fields G M h d n k E t (P:derives G (profile M d n k E))
 (D:derives G (Le d h)) (BT:derives G (Le t M)):
 derives G (And (Le n (data M h)) (And (Le k (data M h)) (And (Le E (data M h)) (Le t (data M h))))).
Proof.
 assert (SC:derives G (Le (Add M d) (data M h))) by
 (eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact D|apply ArithmeticAdditionCancellation.extend_right]).
 apply and_intro;[eapply transitive;[eapply and_left;exact P|exact SC]|].
 apply and_intro;[eapply transitive;[eapply and_left;eapply and_right;exact P|exact SC]|].
 apply and_intro.
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
   eapply transitive;[eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticEnvironmentLiftBudget.monotone;exact D|do 2 eapply and_right;exact P]|].
   apply ArithmeticDigitBounds.extend_left.
 - eapply transitive;[exact BT|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticAdditionCancellation.extend_right]].
Defined.
Definition init_reserve G M h W R V T K (B:derives G (Le (seed M h) W)):
 derives G (ArithmeticFusedZeroReentry.reserve (ArithmeticTypedModelSyntax.instance W R V T K) (data M h)).
Proof.
 apply and_intro.
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[exact B|apply ArithmeticTypedModelSyntax.syntax_cover]].
 - apply and_intro.
   + eapply transitive;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]|exact B].
   + eapply transitive;[eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticDigitBounds.extend_left]|].
     eapply transitive;[exact B|apply ArithmeticTypedModelSyntax.normal_cover].
Defined.
Definition next_reserve G N A L C q (R:derives G (ArithmeticFusedZeroReentry.reserve N A)) :
 derives G (ArithmeticFusedZeroReentry.reserve (ArithmeticSupportedLiftInstances.output N L C q) A).
Proof.
 apply and_intro;[eapply transitive;[eapply and_left;exact R|apply ArithmeticJointWorkerHelpers.source_syntax]|].
 apply and_intro.
 - eapply transitive;[eapply and_left;eapply and_right;exact R|].
   eapply transitive;[|apply ArithmeticJointWorkerDataGuards.worker_data].
   eapply transitive;[|apply ArithmeticBoundedWorkerLimits.data_cover_0].
   apply ArithmeticCallBounds.forget_successor,ArithmeticCallBounds.forget_successor,reflexive.
 - eapply transitive;[do 2 eapply and_right;exact R|apply ArithmeticJointWorkerHelpers.source_normal].
Defined.
Definition domain G S N M h d n k E t v (MS:derives G (conditions S)) (MN:derives G (conditions N))
 (CN:derives G (ArithmeticFusedTerminalEnvironment.covers N S))
 (P:derives G (profile M d n k E)) (D:derives G (Le d h)) (BT:derives G (Le t M))
 (R:derives G (ArithmeticFusedZeroReentry.reserve N (data M h)))
 (SE:derives G (ArithmeticTypedEnvironmentSyntax.scoped S n k E))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment S n E))
 (ST:derives G (fact (syntax_table S) (Succ (syntax_bound S)) Scope [k;t]))
 (H:derives G (ArithmeticTypedEnvironmentSyntax.replaced S Zero n E t v)):
 derives G (ArithmeticTypedEnvironmentSyntax.replaced N Zero n E t v).
Proof.
 eapply (ArithmeticFusedZeroReentry.recover _ S N (data M h) n k E t v).
 apply and_intro;[exact MS|apply and_intro;[exact MN|apply and_intro]].
 - apply and_intro;[exact (original_model G S MS)|apply and_intro;[exact (worker_model G S MS)|]].
   apply and_intro;[exact SE|apply and_intro;[exact ST|exact (fields G M h d n k E t P D BT)]].
 - apply and_intro;[exact H|apply and_intro;[exact NE|apply and_intro;[exact R|]]].
   apply and_intro;[eapply and_left;exact CN|eapply and_left;eapply and_right;exact CN].
Defined.
End ArithmeticFusedZeroBinderBudget.
Print Assumptions ArithmeticFusedZeroBinderBudget.next.
Print Assumptions ArithmeticFusedZeroBinderBudget.next_reserve.
Print Assumptions ArithmeticFusedZeroBinderBudget.domain.
