(** The same source-selected endpoint proof closes both literal beta
    obligations. Each conclusion is the existing rule-11 duty. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticSourceCutClosure ArithmeticSourceBetaChildren ArithmeticSourceWorkerCases ArithmeticTypedSourceGradeRuleBasis
 ArithmeticSourceTreeInduction ArithmeticSourceBottomObservation ArithmeticSourcePacketWindow ArithmeticSourceStageUse ArithmeticSourcePremiseInduction ArithmeticCheckerRules ArithmeticOrderDeductions ArithmeticTypedSourceGradeWindow ArithmeticTypedSourceGradedBetaWindow ArithmeticSourceBetaSelection ArithmeticSourceBetaDirectCases.
Module ArithmeticSourceBetaEndpointRule.
Import ListNotations ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Theorem original (T:ArithmeticSourceBetaSelection.endpoints):ArithmeticSourceCutClosure.duty 11.
Proof.
 apply ArithmeticSourceWorkerCases.rule_beta_with;intros G e a b c r d i k w p tr origin domain raw.
 eapply and_left;exact (ArithmeticSourceBetaDirectCases.run T G e a b c r d i k w p tr origin domain raw).
Qed.
Theorem graded (T:ArithmeticSourceBetaSelection.endpoints):ArithmeticTypedSourceGradeRuleBasis.duty 11.
Proof.
 apply ArithmeticTypedSourceGradedBetaWindow.rule_beta_with;intros G e a b c r d i k w p tr origin domain raw.
 eapply and_right;exact (ArithmeticSourceBetaDirectCases.run T G e a b c r d i k w p tr origin domain raw).
Qed.
Definition packet_window (T:ArithmeticSourceBetaSelection.endpoints_with true):
 ArithmeticSourceWorkerCases.at_window_guard true ArithmeticSourceBetaChildren.answer.
Proof. intros G e a b c r d i k w p tr origin domain raw extra;eapply and_left;exact (ArithmeticSourceBetaDirectCases.run_with true T G e a b c r d i k w p tr origin domain raw extra). Defined.
Definition grade_window (T:ArithmeticSourceBetaSelection.endpoints_with true):
 ArithmeticSourceWorkerCases.at_window_guard true ArithmeticTypedSourceGradedBetaWindow.answer.
Proof. intros G e a b c r d i k w p tr origin domain raw extra;eapply and_right;exact (ArithmeticSourceBetaDirectCases.run_with true T G e a b c r d i k w p tr origin domain raw extra). Defined.
Theorem joined (T:ArithmeticSourceBetaSelection.endpoints_with true):
 ArithmeticSourceTreeInduction.local_with_prior ArithmeticTypedSourceGradeWindow.template ArithmeticSourceBottomObservation.ambient ArithmeticCheckerRules.rule_beta ArithmeticSourceWorkerCases.beta_layout.
Proof.
 intros G e c cs AM M E J C tests V past forest;rewrite ArithmeticTypedSourceGradeWindow.exact_template;apply imp_intro.
 match goal with |-derives (?U::?S) _=>pose proof (here S U) as cap end.
 pose proof (ArithmeticTypedSourceGradeWindow.old_before _ e c cap (under _ _ _ past)) as old.
 pose proof (ArithmeticSourceTreeInduction.children_below _ _ _ _ _ E) as below.
 pose proof (ArithmeticSourceTreeInduction.restrict_before _ _ _ _ (under _ _ _ below) old) as previous.
 pose (children:=ArithmeticSourceTreeInduction.subgoals ArithmeticSourceWorkerCases.beta_layout).
 pose proof (ArithmeticSourcePremiseInduction.from_children (length children) _ ArithmeticSourcePacketWindow.template e cs cs children eq_refl (under _ _ _ M) previous (ArithmeticOrderDeductions.reflexive _ _) (under _ _ _ C)) as ff.
 pose proof (ArithmeticSourceWorkerCases.rule_beta_guard true (packet_window T) _ e c cs (under _ _ _ AM) (under _ _ _ M) (under _ _ _ E) (under _ _ _ J) (under _ _ _ C) (under _ _ _ tests) (under _ _ _ V) ff cap) as out.
 rewrite ArithmeticSourcePacketWindow.template_exact in out;apply and_intro;[exact out|].
 exact (ArithmeticTypedSourceGradedBetaWindow.rule_beta_guard true (grade_window T) _ e c cs (under _ _ _ M) (under _ _ _ (ArithmeticSourceStageUse.ambient_room G e AM)) (under _ _ _ E) (under _ _ _ J) (under _ _ _ C) (under _ _ _ tests) (under _ _ _ V) cap old (under _ _ _ forest) out).
Qed.
End ArithmeticSourceBetaEndpointRule.
Print Assumptions ArithmeticSourceBetaEndpointRule.original.
Print Assumptions ArithmeticSourceBetaEndpointRule.graded.
Print Assumptions ArithmeticSourceBetaEndpointRule.joined.
