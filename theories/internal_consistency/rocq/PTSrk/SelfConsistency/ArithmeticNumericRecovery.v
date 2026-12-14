(** Exact-head recovery of original Positive facts by bounded code induction.
    No source-carrier inclusion or exponentially large target is required. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCheckerInversion
 ArithmeticHornCases ArithmeticPositiveCases ArithmeticPositiveChildCodes ArithmeticNumericConstructors
 ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticCallCongruence ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticNumericRecoverySyntax.
Module ArithmeticNumericRecovery.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases
 ArithmeticPositiveCases.ArithmeticPositiveCases ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence
 ArithmeticNumericRecoverySyntax.ArithmeticNumericRecoverySyntax.
Definition head_monotone G op a n b m (HA:derives G (Le a b)) (HN:derives G (Le n m)) :
 derives G (Le (invoke op [a;n]) (invoke op [b;m])).
Proof. apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HA|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HN|apply reflexive]. Defined.
Definition child_head G odd a n : derives G
 (Le (invoke Positive [a;n]) (invoke Positive [constructor odd a;value odd n])).
Proof.
 apply head_monotone;[apply forget_successor,ArithmeticPairDeductions.right_bound|].
 destruct odd;cbn [value];[apply ArithmeticOrderDeductions.successor_right|];
 apply ArithmeticAdditionCancellation.extend_right.
Defined.
Definition one_branch G B R W T a n (MT:derives G (model W T (Succ W)))
 (HC:derives G (Le (invoke Positive [a;n]) W)) :
 branch positive_one G B R (Succ B) (invoke Positive [a;n]) (fact T (Succ W) Positive [a;n]).
Proof.
 unfold branch;rewrite raise_zero.
 match goal with |-derives ?C _=>pose proof (one_head C R (Succ B) a n (here _ _)) as HE end.
 eapply two_equal;[eapply first_argument;exact HE|eapply second_argument;exact HE|].
 apply ArithmeticNumericConstructors.one;[apply under;exact MT|].
 eapply left_equality;[apply symmetry;exact HE|apply under;exact HC].
Defined.
Definition digit_branch G odd B R W T a n (MT:derives G (model W T (Succ W)))
 (HP:derives G (before (property B R W T) a)) (HC:derives G (Le (invoke Positive [a;n]) W)) :
 branch (digit_clause odd) G B R (Succ B) (invoke Positive [a;n]) (fact T (Succ W) Positive [a;n]).
Proof.
 pose proof (push 2 B G _ MT) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 2 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 2 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite invoke_rename in PC;cbn [map] in PC.
 unfold branch;rewrite locals;unfold raise;rewrite fact_rename;cbn [map rename_term].
 match goal with |-derives ?C _=>
 pose proof (digit_head C odd R (Succ B) a n (here _ _)) as HE;
 pose proof (digit_fact C odd R (Succ B) (invoke Positive [a;n]) (here _ _)) as HF;
 assert (HD:derives C (Le (invoke Positive [constructor odd (Var 0);value odd (Var 1)]) (up 2 W))) end.
 { eapply left_equality;[apply symmetry;exact HE|apply under;exact PC]. }
 eapply two_equal;[eapply first_argument;exact HE|eapply second_argument;exact HE|].
 apply ArithmeticNumericConstructors.digit;[apply under;exact PM| |exact HD].
 eapply prior;[apply under;exact PP| |exact HF|eapply transitive;[apply child_head|exact HD]].
 eapply right_equality;[eapply first_argument;exact HE|apply ArithmeticPairDeductions.right_bound].
Defined.
Definition point_step G B R W T a n (MR:derives G (model B R (Succ B)))
 (MT:derives G (model W T (Succ W))) (HP:derives G (before (property B R W T) a))
 (HF:derives G (fact R (Succ B) Positive [a;n])) (HC:derives G (Le (invoke Positive [a;n]) W)) :
 derives G (fact T (Succ W) Positive [a;n]).
Proof.
 eapply checker;[|exact MR|eapply and_left;exact HF|eapply and_right;exact HF].
 change (branches [positive_one;positive_even;positive_odd] G B R (Succ B)
 (invoke Positive [a;n]) (fact T (Succ W) Positive [a;n])).
 split;[exact (one_branch G B R W T a n MT HC)|].
 split;[exact (digit_branch G false B R W T a n MT HP HC)|].
 split;[exact (digit_branch G true B R W T a n MT HP HC)|exact tt].
Defined.
Definition at_step G B R W T a (MR:derives G (model B R (Succ B)))
 (MT:derives G (model W T (Succ W))) (HP:derives G (before (property B R W T) a)) :
 derives G (at_code B R W T a).
Proof.
 pose proof (push 1 B G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 1 B G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 1 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply point_step;[relax PR|relax PT|relax PP|apply under,here|apply here].
Defined.
Definition all_recover G B R W T (MR:derives G (model B R (Succ B)))
 (MT:derives G (model W T (Succ W))) : derives G (All (property B R W T)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT.
 apply all_intro,imp_intro;eapply at_step;[relax PR|relax PT|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property B R W T)) end;apply here.
Defined.
Definition positive G B R W T a n (MR:derives G (model B R (Succ B)))
 (MT:derives G (model W T (Succ W))) (HF:derives G (fact R (Succ B) Positive [a;n]))
 (HC:derives G (Le (invoke Positive [a;n]) W)) : derives G (fact T (Succ W) Positive [a;n]).
Proof.
 pose proof (all_elim G _ a (all_recover G B R W T MR MT)) as H;rewrite property_inst in H.
 exact (use_at G B R W T a n H HF HC).
Defined.
End ArithmeticNumericRecovery.
Print Assumptions ArithmeticNumericRecovery.all_recover.
Print Assumptions ArithmeticNumericRecovery.positive.
