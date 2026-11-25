(** Recover actual original Shift in an arbitrary polynomial-sized target.
    Only the literal root query needs a bound; all hidden recursive queries
    and numeral premises are derived from the source certificate. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHornCases ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBinaryConstructors ArithmeticShiftConstructors
 ArithmeticScopePolynomialRecovery ArithmeticShiftHeadRecoverySyntax ArithmeticShiftHeadRecoveryLeaves ArithmeticShiftHeadRecoveryNodes.
Module ArithmeticShiftHeadRecovery.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornCases.ArithmeticHornCases
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticShiftHeadRecoverySyntax.ArithmeticShiftHeadRecoverySyntax
 ArithmeticShiftHeadRecoveryLeaves.ArithmeticShiftHeadRecoveryLeaves ArithmeticShiftHeadRecoveryNodes.ArithmeticShiftHeadRecoveryNodes.
Definition point_step G B R W T D t k u
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (HC:derives G (Le (ArithmeticScopePolynomialRecovery.capacity D) W))
 (HP:derives G (before (property B R W T D) t))
 (HF:derives G (fact R (Succ B) Shift [k;t;u]))
 (HB:derives G (Le (invoke Shift [k;t;u]) D)) : derives G (fact T (Succ W) Shift [k;t;u]).
Proof.
 eapply checker;[|exact MR|eapply and_left;exact HF|eapply and_right;exact HF].
 change (branches [shift_sort;shift_below;shift_above;clause PiNode;clause LamNode;clause AppNode]
 G B R (Succ B) (invoke Shift [k;t;u]) (fact T (Succ W) Shift [k;t;u])).
 split;[exact (copy_branch G false B R W T D k t u MR MT HC HB)|].
 split;[exact (copy_branch G true B R W T D k t u MR MT HC HB)|].
 split;[exact (above_branch G B R W T D k t u MR MT HC HB)|].
 split;[exact (node_branch G PiNode B R W T D t k u MT HC HP HB)|].
 split;[exact (node_branch G LamNode B R W T D t k u MT HC HP HB)|].
 split;[exact (node_branch G AppNode B R W T D t k u MT HC HP HB)|exact tt].
Defined.
Definition at_step G B R W T D t
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (HC:derives G (Le (ArithmeticScopePolynomialRecovery.capacity D) W))
 (HP:derives G (before (property B R W T D) t)) : derives G (at_code B R W T D t).
Proof.
 pose proof (push 2 B G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 2 B G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 2 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite ArithmeticScopePolynomialRecovery.capacity_rename in PC.
 pose proof (push 2 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro.
 eapply point_step;[relax PR|relax PT|relax PC|relax PP|apply under,here|apply here].
Defined.
Definition all_recover G B R W T D
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (HC:derives G (Le (ArithmeticScopePolynomialRecovery.capacity D) W)) : derives G (All (property B R W T D)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT.
 pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite ArithmeticScopePolynomialRecovery.capacity_rename in PC.
 apply all_intro,imp_intro;eapply at_step;[relax PR|relax PT|relax PC|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property B R W T D)) end;apply here.
Defined.
Definition recover G B R W T D t k u
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (HC:derives G (Le (ArithmeticScopePolynomialRecovery.capacity D) W))
 (HF:derives G (fact R (Succ B) Shift [k;t;u]))
 (HB:derives G (Le (invoke Shift [k;t;u]) D)) : derives G (fact T (Succ W) Shift [k;t;u]).
Proof.
 pose proof (all_elim G _ t (all_recover G B R W T D MR MT HC)) as H;rewrite property_inst in H.
 exact (use_at G B R W T D t k u H HF HB).
Defined.
Definition universal : derives []
 (All (All (All (All (All (All (All (All
 (Imp (model (Var 7) (Var 6) (Succ (Var 7)))
 (Imp (model (Var 5) (Var 4) (Succ (Var 5)))
 (Imp (Le (ArithmeticScopePolynomialRecovery.capacity (Var 3)) (Var 5))
 (Imp (fact (Var 6) (Succ (Var 7)) Shift [Var 1;Var 2;Var 0])
 (Imp (Le (invoke Shift [Var 1;Var 2;Var 0]) (Var 3))
 (fact (Var 4) (Succ (Var 5)) Shift [Var 1;Var 2;Var 0])))))))))))))).
Proof. do 8 apply all_intro;do 5 apply imp_intro;eapply recover;
 [do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Defined.
End ArithmeticShiftHeadRecovery.
Print Assumptions ArithmeticShiftHeadRecovery.all_recover.
Print Assumptions ArithmeticShiftHeadRecovery.recover.
Print Assumptions ArithmeticShiftHeadRecovery.universal.
