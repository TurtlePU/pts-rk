(** Bounded count induction constructs an existing literal normal history
    from every actual accepted head path. No normalization premise is added. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram
 ArithmeticHeadPathProgram ArithmeticHeadPathZero ArithmeticHeadPathHistorySyntax.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistorySyntax ArithmeticNormalHistoryConstructors ArithmeticNormalStepProgram ArithmeticNormalStepConstructors ArithmeticClauseAssignments ArithmeticCallBounds.
Module ArithmeticHeadPathHistory.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHeadPathHistorySyntax.ArithmeticHeadPathHistorySyntax.
Import ArithmeticNormalHistorySyntax.ArithmeticNormalHistorySyntax
 ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticHeadPathHistorySyntax.ArithmeticHeadPathHistorySyntax.
Definition identity_branch G P T m H M Q j n t u
 (HC:derives G (Le (limit P) M)) (HF:derives G (ArithmeticHeadPathProgram.fact P H n t j u)) :
 branch ArithmeticHeadPathProgram.identity_rule G P T m H (Succ P)
 (ArithmeticHeadPathProgram.query n t j u) (result M Q n t u j).
Proof.
 assert (BU:derives G (Le u M)).
 { eapply transitive;[apply reflects;exact (field_bound G H (Succ P) Context [n;t;j;u] 3 HF)|apply source_cover;exact HC]. }
 pose proof (push 2 P G _ BU) as PB;unfold raise in PB;cbn [rename_formula] in PB.
 pose proof (ArithmeticHeadPathZero.identity_branch G P T m H n t j u) as HE.
 unfold branch,raise in HE;cbn [rename_formula] in HE.
 unfold branch,raise;rewrite result_rename.
 apply ArithmeticNormalHistoryConstructors.stopped;[eapply and_right;exact HE|relax PB].
Defined.
Definition step_branch G P T m H M Q j n t u
 (MQ:derives G (ArithmeticNormalStepProgram.model M T m Q))
 (HC:derives G (Le (limit P) M))
 (HP:derives G (before (property P H M Q) j))
 (HF:derives G (ArithmeticHeadPathProgram.fact P H n t j u)) :
 branch ArithmeticHeadPathProgram.step_rule G P T m H (Succ P)
 (ArithmeticHeadPathProgram.query n t j u) (result M Q n t u j).
Proof.
 pose proof (push 6 P G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalStepProgram.model_rename in PQ.
 pose proof (push 6 P G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 6 P G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 assert (BJ:derives G (Le j P)).
 { apply reflects;exact (field_bound G H (Succ P) Context [n;t;j;u] 2 HF). }
 pose proof (push 6 P G _ BJ) as PJ;unfold raise in PJ;cbn [rename_formula] in PJ.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?D _=>
 pose proof (argument D ArithmeticHeadPathProgram.step_rule T m H (Succ P) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument D ArithmeticHeadPathProgram.step_rule T m H (Succ P) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 1 eq_refl (here _ _)) as ET;
 pose proof (argument D ArithmeticHeadPathProgram.step_rule T m H (Succ P) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 2 eq_refl (here _ _)) as EJ;
 pose proof (argument D ArithmeticHeadPathProgram.step_rule T m H (Succ P) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 3 eq_refl (here _ _)) as EU;
 pose proof (recursive_premise D ArithmeticHeadPathProgram.step_rule T m H (Succ P)
 (ArithmeticHeadPathProgram.query n t j u) 0 Context [Var 0;Var 5;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as PATH;
 pose proof (external_premise D ArithmeticHeadPathProgram.step_rule T m H (Succ P)
 (ArithmeticHeadPathProgram.query n t j u) 0 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget)
 [Var 0;Var 1;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as WEAK end.
 cbn [nth] in EN,ET,EJ,EU.
 eapply equal_n;[exact EN|eapply equal_t;[exact ET|eapply equal_u;[exact EU|eapply equal_j;[exact EJ|]]]].
 eapply (ArithmeticNormalHistoryConstructors.prepend _ (up 6 M) (up 6 Q) (Var 0)
 (Var 1) (Var 5) (Var 3) (Succ (Var 2)) (Var 2)).
 - eapply transitive;[|apply source_cover;relax PC].
   eapply left_equality;[apply symmetry;exact EJ|relax PJ].
 - apply eq_reflexivity.
 - eapply ArithmeticNormalStepConstructors.weak;[relax PQ|exact WEAK| |].
   + eapply transitive;[relax (variable_bound 6 P G 4 ltac:(lia))|apply source_cover;relax PC].
   + eapply head_cover;[relax PC|relax (variable_bound 6 P G 0 ltac:(lia))|relax (variable_bound 6 P G 1 ltac:(lia))|relax (variable_bound 6 P G 5 ltac:(lia))].
 - eapply prior;[relax PP|eapply right_equality;[exact EJ|apply reflexive]|exact PATH].
Defined.
Definition point_step G P T m H M Q j n t u
 (MH:derives G (ArithmeticHeadPathProgram.model P T m H))
 (MQ:derives G (ArithmeticNormalStepProgram.model M T m Q))
 (HC:derives G (Le (limit P) M))
 (HP:derives G (before (property P H M Q) j))
 (HF:derives G (ArithmeticHeadPathProgram.fact P H n t j u)) : derives G (result M Q n t u j).
Proof.
 eapply ArithmeticHeadPathProgram.cases;[|exact MH|exact HF].
 split;[eapply identity_branch;[exact HC|exact HF]|split;[eapply step_branch;[exact MQ|exact HC|exact HP|exact HF]|exact tt]].
Defined.
Definition at_step G P T m H M Q j
 (MH:derives G (ArithmeticHeadPathProgram.model P T m H))
 (MQ:derives G (ArithmeticNormalStepProgram.model M T m Q))
 (HC:derives G (Le (limit P) M))
 (HP:derives G (before (property P H M Q) j)) : derives G (at_code P H M Q j).
Proof.
 pose proof (push 3 P G _ MH) as PH;unfold raise in PH;rewrite ArithmeticHeadPathProgram.model_rename in PH.
 pose proof (push 3 P G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalStepProgram.model_rename in PQ.
 pose proof (push 3 P G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 3 P G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;
 eapply point_step;[relax PH|relax PQ|relax PC|relax PP|apply here].
Defined.
Definition all_paths G P T m H M Q
 (MH:derives G (ArithmeticHeadPathProgram.model P T m H))
 (MQ:derives G (ArithmeticNormalStepProgram.model M T m Q))
 (HC:derives G (Le (limit P) M)) : derives G (All (property P H M Q)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MH) as PH;rewrite ArithmeticHeadPathProgram.model_rename in PH.
 pose proof (renaming _ _ Datatypes.S MQ) as PQ;rewrite ArithmeticNormalStepProgram.model_rename in PQ.
 pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 apply all_intro,imp_intro;eapply at_step;[relax PH|relax PQ|relax PC|].
 match goal with |-derives ?D _=>refine (eq_rect _ (fun A=>derives D A) _ _ (past_property P H M Q)) end;apply here.
Defined.
Definition construct G P T m H M Q n t j u
 (MH:derives G (ArithmeticHeadPathProgram.model P T m H))
 (MQ:derives G (ArithmeticNormalStepProgram.model M T m Q))
 (HC:derives G (Le (limit P) M))
 (HF:derives G (ArithmeticHeadPathProgram.fact P H n t j u)) : derives G (result M Q n t u j).
Proof. pose proof (all_elim G _ j (all_paths G P T m H M Q MH MQ HC)) as HA;rewrite property_inst in HA;exact (use_at G P H M Q j n t u HA HF). Defined.
End ArithmeticHeadPathHistory.
Print Assumptions ArithmeticHeadPathHistory.construct.
