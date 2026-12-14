(** The measured classifier and the source tag of the original Bottom
    occurrence are recovered before the recursive writer is called. *)
From ManuscriptWholeRoot Require Writer Readback.
From ManuscriptWholeSourceWalk Require Occurrence.
From ManuscriptMeasuredRules Require Classifier.
From ManuscriptBinderBudget Require Wide.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptHeightEquality Require TraceEntry.
From ManuscriptMeasuredBottom Require Tagged.
From ManuscriptFormationOffer Require Measured.
From ManuscriptFormationJoin Require TraceEndpoint.
From ManuscriptArithmeticTyping Require HeadFacts.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews.
Import ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.

Section AtRoot.
Variable product_rule : Wide.at_rule Classifier.joint RuleGraph.product_eq.
Variable lambda_rule : Wide.at_rule Classifier.joint RuleGraph.lambda_eq.

Theorem root_formation G e tags (entry : derives G (TraceEntry.entry e))
 (fixed : derives G (Tagged.pair e tags)) :
 derives G (Measured.result (Readback.target e tags)).
Proof.
 exact (ManuscriptWholeSourceWalk.Occurrence.tagged product_rule lambda_rule G e tags (e 8) (nc 0) HeadFacts.empty
   (e 9) ArithmeticTypedSourceTreeViews.bottom_type entry (and_left _ _ _ fixed)
   (Readback.original G e entry) (Readback.occurs G e)).
Qed.

Theorem from_rules (write : Writer.at_occurrence) : TraceEndpoint.elaborates.
Proof.
 intros G e tags z R H K entry room mark fixed raw six labels.
 pose (world := Writer.Models G e tags z R H K entry room mark (and_left _ _ _ fixed) raw six labels).
 exact (Readback.from_measured write G e tags z R H K world fixed (root_formation G e tags entry fixed)).
Qed.
End AtRoot.
Print Assumptions root_formation.
Print Assumptions from_rules.
