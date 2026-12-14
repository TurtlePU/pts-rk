(** Bounded EA induction constructs a standard derivation and an exact count
    witness from every accepted ORIGINAL normal or atomic readback. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBinaryConstructors ArithmeticNormalizedFacts
 ArithmeticReadbackStandardParameters ArithmeticReadbackStandardSetup ArithmeticReadbackStandardOutput
 ArithmeticReadbackStandardSyntax ArithmeticReadbackStandardSteps.
Module ArithmeticReadbackStandard.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticReadbackStandardParameters.ArithmeticReadbackStandardParameters
 ArithmeticReadbackStandardSetup.ArithmeticReadbackStandardSetup ArithmeticReadbackStandardOutput.ArithmeticReadbackStandardOutput
 ArithmeticReadbackStandardSyntax.ArithmeticReadbackStandardSyntax ArithmeticReadbackStandardSteps.ArithmeticReadbackStandardSteps.
Definition point_step G normal P n t d u (HM:derives G (conditions P))
 (HP:derives G (before (property P) d)) (HF:derives G (readback P normal n t d u)) : derives G (result P normal n t d u).
Proof.
 pose proof (input_fields G P normal n t d u HF) as HI.
 destruct normal.
 - eapply ArithmeticNormalizedFacts.cases;[|exact (source_model G P HM)|exact HF].
   split;[exact (atomic_step G P n t d u HM HP HI)|].
   split;[exact (node_step G LamNode P n t d u HM HP HI)|].
   split;[exact (expansion_step G P n t d u HM HP HI)|exact tt].
 - eapply ArithmeticNormalizedFacts.cases;[|exact (source_model G P HM)|exact HF].
   split;[exact (leaf_step G false P n t d u HM HI)|].
   split;[exact (leaf_step G true P n t d u HM HI)|].
   split;[exact (node_step G PiNode P n t d u HM HP HI)|].
   split;[exact (node_step G AppNode P n t d u HM HP HI)|exact tt].
Defined.
Definition at_step G normal P d (HM:derives G (conditions P))
 (HP:derives G (before (property P) d)) : derives G (one_at normal P d).
Proof.
 pose proof (push 3 (source_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 3 (source_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro.
 eapply point_step;[relax PM|relax PP|apply here].
Defined.
Definition all_constructed G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply both_bounded|].
 pose proof (renaming _ _ S HM) as PM;rewrite conditions_rename in PM.
 apply all_intro,imp_intro.
 match goal with |-derives ?C _=>assert (HP:derives C (before (property (rename_parameters S P)) (Var 0)))
 by (refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P));apply here) end.
 apply and_intro;eapply at_step;[apply under;exact PM|exact HP|apply under;exact PM|exact HP].
Defined.
Definition construct G normal P n t d u (HM:derives G (conditions P))
 (HF:derives G (readback P normal n t d u)) : derives G (result P normal n t d u).
Proof.
 pose proof (all_elim G _ d (all_constructed G P HM)) as HA;rewrite property_inst in HA.
 eapply use_one;[|exact HF];destruct normal;[eapply and_left|eapply and_right];exact HA.
Defined.
End ArithmeticReadbackStandard.
Print Assumptions ArithmeticReadbackStandard.all_constructed.
Print Assumptions ArithmeticReadbackStandard.construct.
