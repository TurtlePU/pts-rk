(** Counted head paths preserve the external weak table's original field
    bound, even when the path table itself has a much larger carrier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram
 ArithmeticHeadPathProgram ArithmeticHeadPathZero ArithmeticHeadPathRangeSyntax.
Module ArithmeticHeadPathRange.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHeadPathRangeSyntax.ArithmeticHeadPathRangeSyntax.
Definition identity_branch G V H N T n t j u (HT:derives G (Le t N)) :
 branch ArithmeticHeadPathProgram.identity_rule G V T (Succ N) H (Succ V)
 (ArithmeticHeadPathProgram.query n t j u) (Le u N).
Proof.
 pose proof (push 2 V G _ HT) as PT;unfold raise in PT;cbn [rename_formula] in PT.
 pose proof (ArithmeticHeadPathZero.identity_branch G V T (Succ N) H n t j u) as HE.
 unfold branch,raise in HE;cbn [rename_formula] in HE.
 unfold branch,raise;cbn [rename_formula].
 eapply left_equality;[eapply and_right;exact HE|apply under;exact PT].
Defined.
Definition step_branch G V H N T n t j u (HP:derives G (before (property V H N) j)) :
 branch ArithmeticHeadPathProgram.step_rule G V T (Succ N) H (Succ V)
 (ArithmeticHeadPathProgram.query n t j u) (Le u N).
Proof.
 pose proof (push 6 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold branch,raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 2 eq_refl (here _ _)) as HJ;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 3 eq_refl (here _ _)) as HU;
 pose proof (recursive_premise C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V)
 (ArithmeticHeadPathProgram.query n t j u) 0 Context [Var 0;Var 5;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as PATH;
 pose proof (external_premise C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V)
 (ArithmeticHeadPathProgram.query n t j u) 0 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget)
 [Var 0;Var 1;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as WEAK
 end.
 eapply left_equality;[exact HU|].
 eapply use_at;[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HJ|apply reflexive]]|exact PATH|].
 apply reflects;exact (field_bound _ (up 6 T) (Succ (up 6 N))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;Var 1;Var 4;Var 5] 3 WEAK).
Defined.
Definition point_step G V H N T j n t u
 (HM:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (HP:derives G (before (property V H N) j))
 (HF:derives G (ArithmeticHeadPathProgram.fact V H n t j u)) (HT:derives G (Le t N)) : derives G (Le u N).
Proof.
 eapply ArithmeticHeadPathProgram.cases;[|exact HM|exact HF].
 split;[exact (identity_branch G V H N T n t j u HT)|split;[exact (step_branch G V H N T n t j u HP)|exact tt]].
Defined.
Definition at_step G V H N T j (HM:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (HP:derives G (before (property V H N) j)) : derives G (at_code V H N j).
Proof.
 pose proof (push 3 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticHeadPathProgram.model_rename in PM.
 pose proof (push 3 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 eapply point_step;[relax PM|relax PP|apply under,here|apply here].
Defined.
Definition all_bounded G V H N T (HM:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H)) :
 derives G (All (property V H N)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ S HM) as PM;rewrite ArithmeticHeadPathProgram.model_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V H N)) end;apply here.
Defined.
Definition target_bound G V H N T n t j u (HM:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (HF:derives G (ArithmeticHeadPathProgram.fact V H n t j u)) (HT:derives G (Le t N)) : derives G (Le u N).
Proof.
 pose proof (all_elim G _ j (all_bounded G V H N T HM)) as HA;rewrite property_inst in HA.
 exact (use_at G V H N j n t u HA HF HT).
Defined.
End ArithmeticHeadPathRange.
Print Assumptions ArithmeticHeadPathRange.target_bound.
