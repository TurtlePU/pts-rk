(** Closed EA deductions for actual whole-history node/code bounds and
    scope in fixed carriers. The existing history remains an explicit input;
    these deductions are not a termination or consistency theorem. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallBounds ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming
 ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticNormalHistorySyntax
 ArithmeticNormalStepProgram ArithmeticNormalNodeEnvelope ArithmeticQuadraticEnvelope
 ArithmeticBoundedTermNodes ArithmeticExponentLaws.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistoryNodeSyntax
 ArithmeticNormalHistoryTraversal ArithmeticNormalHistoryRows.
From PTSrk.SelfConsistency Require Import ArithmeticUniformNormalCodeStep ArithmeticNormalHistoryNodes ArithmeticPairEnvelope ArithmeticAffineIterationEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistoryCodeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistoryCodes ArithmeticExponentLaws ArithmeticCallEnvelope.
Module ArithmeticUniformHistoryEnvelope.

Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
 ArithmeticNormalHistorySyntax.ArithmeticNormalHistorySyntax ArithmeticNormalNodeEnvelope.ArithmeticNormalNodeEnvelope.
Import ArithmeticNormalHistoryNodeSyntax.ArithmeticNormalHistoryNodeSyntax.
Import ArithmeticUniformNormalCodeStep.ArithmeticUniformNormalCodeStep.
Import ArithmeticNormalHistoryCodeSyntax.ArithmeticNormalHistoryCodeSyntax.
(** f = B,R,N,T,M,Q,C,H,K,S,b,e,n,L,l,u,c. *)
Definition inputs (f:nat->term):=
 And (ArithmeticNormalNodeEnvelope.models (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)
       (ArithmeticQuadraticEnvelope.value (f 10) (f 14)))
 (And (models (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9)
       (value (f 8) (f 9) (f 11) (f 14)))
 (And (Le (Add (f 12) (f 9)) (f 8))
 (And (Le (ArithmeticQuadraticEnvelope.value (f 10) (f 14)) (f 9))
 (And (history (f 4) (f 5) (f 12) (f 15) (f 16) (f 14) (f 13))
 (And (ArithmeticBoundedTermNodes.entry (f 6) (f 7) (Exp (f 10)) (f 15))
 (And (fact (f 1) (Succ (f 0)) Scope [f 12;f 15])
      (ArithmeticPairEnvelope.envelope (f 11) (f 15)))))))).
Definition output (f:nat->term):=
 And (ArithmeticNormalNodeEnvelope.entry (f 6) (f 7) (f 10) (f 14) (f 16))
     (entry (f 0) (f 1) (f 8) (f 9) (f 11) (f 14) (f 12) (f 16)).
Definition construct G f (HI:derives G (inputs f)) : derives G (output f).
Proof.
 pose proof (and_left _ _ _ HI) as MN.
 pose proof (and_right _ _ _ HI) as D1;pose proof (and_left _ _ _ D1) as MC.
 pose proof (and_right _ _ _ D1) as D2;pose proof (and_left _ _ _ D2) as HN.
 pose proof (and_right _ _ _ D2) as D3;pose proof (and_left _ _ _ D3) as HB.
 pose proof (and_right _ _ _ D3) as D4;pose proof (and_left _ _ _ D4) as HH.
 pose proof (and_right _ _ _ D4) as D5;pose proof (and_left _ _ _ D5) as HT.
 pose proof (and_right _ _ _ D5) as D6;pose proof (and_left _ _ _ D6) as HS.
 pose proof (and_right _ _ _ D6) as HE.
 assert (NT:derives G (ArithmeticNormalNodeEnvelope.entry (f 6) (f 7) (f 10) Zero (f 15))).
 { eapply ArithmeticBoundedTermNodes.enlarge;[|exact HT].
 eapply right_equality;[apply symmetry,ArithmeticQuadraticEnvelope.initial|apply reflexive]. }
 apply and_intro.
 - eapply ArithmeticNormalHistoryNodes.endpoint;[exact MN|exact HH|exact NT].
 - eapply ArithmeticNormalHistoryCodes.endpoint;
 [exact MC|exact MN|exact HN|exact HB|exact HH|exact NT|].
 apply and_intro;[exact HS|].
 eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticAffineIterationEnvelope.initial|exact HE].
Defined.
Definition elementary_output (f:nat->term):=
 And (ArithmeticBoundedTermNodes.entry (f 6) (f 7) (Exp (Exp (Add (f 10) (f 14)))) (f 16))
 (And (fact (f 1) (Succ (f 0)) Scope [f 12;f 16])
 (ArithmeticPairEnvelope.envelope
 (Exp (Add (Succ (f 11)) (Mul (Succ (rate (f 8) (f 9))) (f 14)))) (f 16))).
Definition elementary G f (HI:derives G (inputs f)) : derives G (elementary_output f).
Proof.
 pose proof (construct G f HI) as HX;apply and_intro.
 - apply ArithmeticNormalNodeEnvelope.elementary;eapply and_left;exact HX.
 - apply and_intro;[eapply and_left;eapply and_right;exact HX|].
 eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticAffineIterationEnvelope.elementary|].
 eapply and_right;eapply and_right;exact HX.
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 17
 (Imp (inputs (fun i=>Var (16-i))) (output (fun i=>Var (16-i)))).
Definition closed : derives [] sentence.
Proof. unfold sentence;do 17 apply all_intro;apply imp_intro,construct,here. Defined.
Definition elementary_sentence:=ArithmeticQuantifierBlocks.alls 17
 (Imp (inputs (fun i=>Var (16-i))) (elementary_output (fun i=>Var (16-i)))).
Definition elementary_closed : derives [] elementary_sentence.
Proof. unfold elementary_sentence;do 17 apply all_intro;apply imp_intro,elementary,here. Defined.
End ArithmeticUniformHistoryEnvelope.
Print Assumptions ArithmeticUniformHistoryEnvelope.closed.
Print Assumptions ArithmeticUniformHistoryEnvelope.elementary_closed.
