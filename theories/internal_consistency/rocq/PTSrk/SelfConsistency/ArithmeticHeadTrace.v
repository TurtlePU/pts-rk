(** Every accepted counted head path prepends genuine expansion certificates.
    Budgets and exact counts add, in one fixed family of trace/count models. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticAdditionOrder
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticDomainDeductions
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticHeadPathProgram
 ArithmeticHeadTraceParameters ArithmeticHeadTraceSetup ArithmeticHeadTraceSyntax ArithmeticHeadTraceConstruction.
Module ArithmeticHeadTrace.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticAdditionOrder.ArithmeticAdditionOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHeadTraceParameters.ArithmeticHeadTraceParameters
 ArithmeticHeadTraceSetup.ArithmeticHeadTraceSetup ArithmeticHeadTraceSyntax.ArithmeticHeadTraceSyntax ArithmeticHeadTraceConstruction.ArithmeticHeadTraceConstruction.
Definition successor_index G i h k (HE:derives G (Eq (Succ i) h)) : derives G (Eq (Succ (Add i k)) (Add h k)).
Proof. eapply transitivity;[apply symmetry,left_successor|apply addition_left;exact HE]. Defined.
Definition zero_index G h k (HE:derives G (Eq Zero h)) : derives G (Eq k (Add h k)).
Proof. eapply transitivity;[apply symmetry,left_zero|apply addition_left;exact HE]. Defined.
Definition identity_branch G P n t h u q j (HR:derives G (output P n u q j)) :
 branch ArithmeticHeadPathProgram.identity_rule G (path_bound P) (normal_table P) (Succ (normal_bound P)) (path_table P) (Succ (path_bound P))
 (ArithmeticHeadPathProgram.query n t h u) (output P n t (Add h q) (Add h j)).
Proof.
 pose proof (push 2 (path_bound P) G _ HR) as PR;unfold raise in PR;rewrite output_rename in PR.
 unfold branch,raise;rewrite output_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule (normal_table P) (Succ (normal_bound P)) (path_table P) (Succ (path_bound P)) Context
 [Var 0;Var 1;Zero;Var 1] [n;t;h;u] 1 eq_refl (here _ _)) as HT;
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule (normal_table P) (Succ (normal_bound P)) (path_table P) (Succ (path_bound P)) Context
 [Var 0;Var 1;Zero;Var 1] [n;t;h;u] 2 eq_refl (here _ _)) as HH;
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule (normal_table P) (Succ (normal_bound P)) (path_table P) (Succ (path_bound P)) Context
 [Var 0;Var 1;Zero;Var 1] [n;t;h;u] 3 eq_refl (here _ _)) as HU
 end.
 eapply budget_equal;[apply zero_index;exact HH|].
 eapply count_equal;[apply zero_index;exact HH|].
 eapply source_equal;[eapply transitivity;[apply symmetry;exact HU|exact HT]|apply under;exact PR].
Defined.
Definition step_branch G P n t h u q j (HC:derives G (conditions P))
 (HP:derives G (before (property P) h))
 (HQ:derives G (Le (Add h q) (seed P))) (HJ:derives G (Le (Add h j) (seed P)))
 (HR:derives G (output P n u q j)) :
 branch ArithmeticHeadPathProgram.step_rule G (path_bound P) (normal_table P) (Succ (normal_bound P)) (path_table P) (Succ (path_bound P))
 (ArithmeticHeadPathProgram.query n t h u) (output P n t (Add h q) (Add h j)).
Proof.
 pose proof (push 6 (path_bound P) G _ HC) as PC;unfold raise in PC;rewrite conditions_rename in PC.
 pose proof (push 6 (path_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 6 (path_bound P) G _ HQ) as PQ;unfold raise in PQ;cbn [rename_formula rename_term] in PQ.
 pose proof (push 6 (path_bound P) G _ HJ) as PJ;unfold raise in PJ;cbn [rename_formula rename_term] in PJ.
 pose proof (push 6 (path_bound P) G _ HR) as PR;unfold raise in PR;rewrite output_rename in PR.
 unfold branch,raise;rewrite output_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticHeadPathProgram.step_rule (normal_table P) (Succ (normal_bound P)) (path_table P) (Succ (path_bound P)) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;h;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule (normal_table P) (Succ (normal_bound P)) (path_table P) (Succ (path_bound P)) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;h;u] 1 eq_refl (here _ _)) as ET;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule (normal_table P) (Succ (normal_bound P)) (path_table P) (Succ (path_bound P)) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;h;u] 2 eq_refl (here _ _)) as EH;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule (normal_table P) (Succ (normal_bound P)) (path_table P) (Succ (path_bound P)) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;h;u] 3 eq_refl (here _ _)) as EU;
 pose proof (recursive_premise C ArithmeticHeadPathProgram.step_rule (normal_table P) (Succ (normal_bound P)) (path_table P) (Succ (path_bound P))
 (ArithmeticHeadPathProgram.query n t h u) 0 Context [Var 0;Var 5;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as PATH;
 pose proof (external_premise C ArithmeticHeadPathProgram.step_rule (normal_table P) (Succ (normal_bound P)) (path_table P) (Succ (path_bound P))
 (ArithmeticHeadPathProgram.query n t h u) 0 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget)
 [Var 0;Var 1;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as WEAK;
 assert (BQ:derives C (Le (Succ (Add (Var 2) (up 6 q))) (up 6 (seed P))));
 [|assert (BJ:derives C (Le (Succ (Add (Var 2) (up 6 j))) (up 6 (seed P))))]
 end.
 - eapply left_equality;[apply symmetry,successor_index;exact EH|apply under;exact PQ].
 - eapply left_equality;[apply symmetry,successor_index;exact EH|apply under;exact PJ].
 - eapply budget_equal;[apply successor_index;exact EH|].
   eapply count_equal;[apply successor_index;exact EH|].
   eapply ArithmeticHeadTraceConstruction.step;[apply under;exact PC| | | |exact BQ|exact BJ|].
   + eapply transport;[|exact WEAK].
     split;[exact EN|split;[exact ET|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
   + eapply left_equality;[exact ET|].
     eapply transitive;[apply under;exact (ArithmeticClauseAssignments.variable_bound 6 (path_bound P) G 1 ltac:(lia))|apply (path_size _ (up_parameters 6 P));apply under;exact PC].
   + eapply transitive;[apply under;exact (ArithmeticClauseAssignments.variable_bound 6 (path_bound P) G 4 ltac:(lia))|apply (path_size _ (up_parameters 6 P));apply under;exact PC].
   + eapply use_at;
     [eapply prior;[apply under;exact PP|eapply right_equality;[exact EH|apply reflexive]]|
      apply path_size;apply under;exact PC| |apply forget_successor;exact BQ|apply forget_successor;exact BJ|apply under;exact PR].
     eapply transport;[|exact PATH].
     split;[exact EN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EU|exact tt]]]].
Defined.
Definition point_step G P h n t u q j (HC:derives G (conditions P)) (HP:derives G (before (property P) h))
 (HF:derives G (path P n t h u)) (HQ:derives G (Le (Add h q) (seed P)))
 (HJ:derives G (Le (Add h j) (seed P))) (HR:derives G (output P n u q j)) : derives G (output P n t (Add h q) (Add h j)).
Proof.
 eapply ArithmeticHeadPathProgram.cases;[|exact (path_model G P HC)|exact HF].
 split;[exact (identity_branch G P n t h u q j HR)|].
 split;[exact (step_branch G P n t h u q j HC HP HQ HJ HR)|exact tt].
Defined.
Definition at_step G P h (HC:derives G (conditions P)) (HP:derives G (before (property P) h)) : derives G (one_at P h).
Proof.
 pose proof (push 5 (seed P) G _ HC) as PC;unfold raise in PC;rewrite conditions_rename in PC.
 pose proof (push 5 (seed P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro,imp_intro,imp_intro.
 eapply point_step;[relax PC|relax PP|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_constructed G P (HC:derives G (conditions P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ S HC) as PC;rewrite conditions_rename in PC.
 apply all_intro,imp_intro.
 match goal with |-derives ?C _=>assert (HP:derives C (before (property (rename_parameters S P)) (Var 0)))
 by (refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P));apply here) end.
 eapply at_step;[apply under;exact PC|exact HP].
Defined.
Definition prepend G P h n t u q j (HC:derives G (conditions P))
 (HF:derives G (path P n t h u)) (HQ:derives G (Le (Add h q) (seed P)))
 (HJ:derives G (Le (Add h j) (seed P))) (HR:derives G (output P n u q j)) : derives G (output P n t (Add h q) (Add h j)).
Proof.
 pose proof (all_elim G _ h (all_constructed G P HC)) as HA;rewrite property_inst in HA.
 exact (use_at G P h n t u q j HA (path_size G P HC) HF HQ HJ HR).
Defined.
End ArithmeticHeadTrace.
Print Assumptions ArithmeticHeadTrace.all_constructed.
Print Assumptions ArithmeticHeadTrace.prepend.
