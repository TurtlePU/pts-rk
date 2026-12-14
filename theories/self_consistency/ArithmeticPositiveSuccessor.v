(** A literal bounded EA induction gives the square bound on consecutive
    Positive codes, retaining the explicit code-one exception. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticDiscreteOrder ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticCallBounds ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticCheckerInversion ArithmeticHornCases ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticPositiveInjectivity ArithmeticSuccessorCodeBounds ArithmeticPositiveSuccessorSyntax ArithmeticPositiveSuccessorSteps.
Module ArithmeticPositiveSuccessor.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticDiscreteOrder ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticSuccessorCodeBounds.ArithmeticSuccessorCodeBounds
 ArithmeticPositiveSuccessorSyntax.ArithmeticPositiveSuccessorSyntax ArithmeticPositiveSuccessorSteps.ArithmeticPositiveSuccessorSteps.
Definition point_step G W T a n b (HM:derives G (model W T (Succ W)))
 (HP:derives G (before (property W T) a))
 (HF:derives G (fact T (Succ W) Positive [a;n]))
 (HK:derives G (fact T (Succ W) Positive [b;Succ n])) : derives G (result a b).
Proof.
 eapply checker;[|exact HM|eapply and_left;exact HF|eapply and_right;exact HF].
 change (branches [positive_one;positive_even;positive_odd] G W T (Succ W)
 (invoke Positive [a;n]) (result a b)).
 split;[exact (one_step G W T a n b HM HK)|].
 split;[exact (even_step G W T a n b HM HK)|].
 split;[exact (odd_step G W T a n b HM HP HK)|exact tt].
Defined.
Definition at_step G W T a (HM:derives G (model W T (Succ W)))
 (HP:derives G (before (property W T) a)) : derives G (at_code W T a).
Proof.
 pose proof (push 2 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 2 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold at_code;rewrite !ArithmeticPositiveInjectivity.twice.
 apply all_intro,imp_intro,all_intro,imp_intro,imp_intro,imp_intro.
 eapply point_step;[relax PM|relax PP|apply under,here|apply here].
Defined.
Definition all_successors G W T (HM:derives G (model W T (Succ W))) : derives G (All (property W T)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM;cbn [rename_term] in PM.
 apply all_intro,imp_intro;apply at_step;[apply under;exact PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T)) end;apply here.
Defined.
Definition bound G W T a n b (HM:derives G (model W T (Succ W)))
 (HF:derives G (fact T (Succ W) Positive [a;n]))
 (HK:derives G (fact T (Succ W) Positive [b;Succ n])) : derives G (result a b).
Proof.
 pose proof (all_elim G _ a (all_successors G W T HM)) as H;rewrite property_inst in H.
 eapply use_at;[exact H| | |exact HF|exact HK].
 - apply reflects;exact (field_bound G T (Succ W) Positive [a;n] 1 HF).
 - apply reflects;exact (field_bound G T (Succ W) Positive [b;Succ n] 0 HK).
Defined.
End ArithmeticPositiveSuccessor.
Print Assumptions ArithmeticPositiveSuccessor.all_successors.
Print Assumptions ArithmeticPositiveSuccessor.bound.
