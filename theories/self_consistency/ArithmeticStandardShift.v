(** Internal count-preserving insertion for every accepted scoped standard reduction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBinaryConstructors ArithmeticStandardProgram
 ArithmeticStandardShiftSetup ArithmeticStandardShiftSyntax ArithmeticStandardShiftSteps.
Module ArithmeticStandardShift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticStandardShiftSetup.ArithmeticStandardShiftSetup ArithmeticStandardShiftSyntax.ArithmeticStandardShiftSyntax
 ArithmeticStandardShiftSteps.ArithmeticStandardShiftSteps.
Definition point_step G P u n k t j a b (HM:derives G (conditions P))
 (HP:derives G (before (property P) u)) (HK:derives G (Le k n)) (HS:derives G (scope P n u))
 (HF:derives G (source P n t j u)) (HI:derives G (shifted P k t a)) (HO:derives G (shifted P k u b)) :
 derives G (output P n a j b).
Proof.
 pose proof (root_bound G P n k t j u a b HM HF HI HO) as HB.
 eapply ArithmeticStandardProgram.cases;[|exact (source_standard G P HM)|exact HF].
 split;[exact (leaf_branch G false P n k t j u a b HM HK HI HO HB)|].
 split;[exact (leaf_branch G true P n k t j u a b HM HK HI HO HB)|].
 split;[exact (node_branch G PiNode P n k t j u a b HM HK HI HO HB HP HS)|].
 split;[exact (node_branch G LamNode P n k t j u a b HM HK HI HO HB HP HS)|].
 split;[exact (node_branch G AppNode P n k t j u a b HM HK HI HO HB HP HS)|exact tt].
Defined.
Definition at_step G P u (HM:derives G (conditions P))
 (HP:derives G (before (property P) u)) : derives G (at_code P u).
Proof.
 pose proof (push 6 (base P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 6 (base P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro,imp_intro,imp_intro,imp_intro.
 eapply point_step;[relax PM|relax PP|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_shifted G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P)) end;apply here.
Defined.
Definition transport G P n k t j u a b (HM:derives G (conditions P))
 (HK:derives G (Le k n)) (HS:derives G (scope P n u))
 (HF:derives G (source P n t j u)) (HI:derives G (shifted P k t a)) (HO:derives G (shifted P k u b)) :
 derives G (output P n a j b).
Proof.
 pose proof (all_elim G _ u (all_shifted G P HM)) as D;rewrite property_inst in D.
 exact (use_at G P u n k t j a b D HK HS HF HI HO).
Defined.
End ArithmeticStandardShift.
Print Assumptions ArithmeticStandardShift.all_shifted.
Print Assumptions ArithmeticStandardShift.transport.
