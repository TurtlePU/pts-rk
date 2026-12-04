(** Recover every original Shift leaf, including both literal numeral
    premises of the incrementing-variable rule, with polynomial capacity. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticDomainDeductions ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallArguments ArithmeticCallCongruence ArithmeticFactTransport
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseFormula
 ArithmeticClauseRenaming ArithmeticClauseArguments ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticPairDeductions ArithmeticShiftConstructors
 ArithmeticNaturalHeadRecovery ArithmeticScopePolynomialRecovery ArithmeticShiftHeadRecoverySyntax.
Module ArithmeticShiftHeadRecoveryLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCallArguments.ArithmeticCallArguments ArithmeticCallCongruence.ArithmeticCallCongruence
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticShiftHeadRecoverySyntax.ArithmeticShiftHeadRecoverySyntax.
Lemma copy_size variable : local_count (ArithmeticShiftConstructors.leaf_clause variable)=3.
Proof. destruct variable;reflexivity. Qed.
Lemma copy_head variable : head (ArithmeticShiftConstructors.leaf_clause variable)=invoke Shift
 [Var 0;unary (ArithmeticShiftConstructors.leaf_tag variable) (Var 1);unary (ArithmeticShiftConstructors.leaf_tag variable) (Var 1)].
Proof. destruct variable;reflexivity. Qed.
Definition copy_natural G variable T n t
 (H:derives G (matrix (ArithmeticShiftConstructors.leaf_clause variable) T n t)) :
 derives G (fact (up 3 T) (up 3 n) Natural [Var 1;Var 2]).
Proof. destruct variable;match type of H with derives _ (matrix ?c _ _ _) =>
 exact (premise G c T n t 0 Natural [Var 1;Var 2] ltac:(cbn;lia) eq_refl H) end. Defined.
Definition copy_guard G variable T n t
 (H:derives G (matrix (ArithmeticShiftConstructors.leaf_clause variable) T n t)) :
 derives G (ArithmeticShiftConstructors.condition variable (Var 0) (Var 2)).
Proof. destruct variable;[exact (and_left _ _ _ (tests G shift_below T n t H))|apply eq_reflexivity]. Defined.
Definition leaf_field G tag k a u D (H:derives G (Le (invoke Shift [k;unary tag a;u]) D)) : derives G (Le a D).
Proof.
 eapply transitive;[apply forget_successor,ArithmeticPairDeductions.right_bound|].
 eapply transitive;[exact (call_field G Shift [k;unary tag a;u] 1)|exact H].
Defined.
Definition output_field G k t a D (H:derives G (Le (invoke Shift [k;t;unary TVar a]) D)) : derives G (Le a D).
Proof.
 eapply transitive;[apply forget_successor,ArithmeticPairDeductions.right_bound|].
 eapply transitive;[exact (call_field G Shift [k;t;unary TVar a] 2)|exact H].
Defined.
Definition copy_branch G variable B R W T D k t u
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (HC:derives G (Le (ArithmeticScopePolynomialRecovery.capacity D) W))
 (HB:derives G (Le (invoke Shift [k;t;u]) D)) :
 branch (ArithmeticShiftConstructors.leaf_clause variable) G B R (Succ B)
 (invoke Shift [k;t;u]) (fact T (Succ W) Shift [k;t;u]).
Proof.
 pose proof (push 3 B G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 3 B G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 3 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite ArithmeticScopePolynomialRecovery.capacity_rename in PC.
 pose proof (push 3 B G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite invoke_rename in PB;cbn [map] in PB.
 unfold branch;rewrite copy_size;unfold raise;rewrite fact_rename;cbn [map rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticShiftConstructors.leaf_clause variable) R (Succ B) Shift
 [Var 0;unary (ArithmeticShiftConstructors.leaf_tag variable) (Var 1);unary (ArithmeticShiftConstructors.leaf_tag variable) (Var 1)] [k;t;u] 0 (copy_head variable) (here _ _)) as EK;
 pose proof (argument C (ArithmeticShiftConstructors.leaf_clause variable) R (Succ B) Shift
 [Var 0;unary (ArithmeticShiftConstructors.leaf_tag variable) (Var 1);unary (ArithmeticShiftConstructors.leaf_tag variable) (Var 1)] [k;t;u] 1 (copy_head variable) (here _ _)) as ET;
 pose proof (argument C (ArithmeticShiftConstructors.leaf_clause variable) R (Succ B) Shift
 [Var 0;unary (ArithmeticShiftConstructors.leaf_tag variable) (Var 1);unary (ArithmeticShiftConstructors.leaf_tag variable) (Var 1)] [k;t;u] 2 (copy_head variable) (here _ _)) as EU;
 pose proof (copy_natural C variable R (Succ B) (invoke Shift [k;t;u]) (here _ _)) as HN;
 pose proof (copy_guard C variable R (Succ B) (invoke Shift [k;t;u]) (here _ _)) as HG end.
 rewrite copy_size in EK,ET,EU;cbn [nth] in EK,ET,EU.
 match goal with |-derives ?C _=>assert (HD:derives C (Le
 (invoke Shift [Var 0;unary (ArithmeticShiftConstructors.leaf_tag variable) (Var 1);unary (ArithmeticShiftConstructors.leaf_tag variable) (Var 1)]) (up 3 D))) end.
 { eapply query_equal;[apply symmetry;exact EK|apply symmetry;exact ET|apply symmetry;exact EU|relax PB]. }
 eapply three_equal;[exact EK|exact ET|exact EU|].
 eapply ArithmeticShiftConstructors.copy;[relax PT| |exact HG|].
 - eapply ArithmeticNaturalHeadRecovery.bounded;[relax PR|relax PT|apply ArithmeticScopePolynomialRecovery.numeral_cover;relax PC|exact HN|].
   eapply leaf_field;exact HD.
 - eapply transitive;[exact HD|apply ArithmeticScopePolynomialRecovery.data_cover;relax PC].
Defined.
Definition above_branch G B R W T D k t u
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (HC:derives G (Le (ArithmeticScopePolynomialRecovery.capacity D) W))
 (HB:derives G (Le (invoke Shift [k;t;u]) D)) :
 branch shift_above G B R (Succ B) (invoke Shift [k;t;u]) (fact T (Succ W) Shift [k;t;u]).
Proof.
 pose proof (push 4 B G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 4 B G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 4 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite ArithmeticScopePolynomialRecovery.capacity_rename in PC.
 pose proof (push 4 B G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite invoke_rename in PB;cbn [map] in PB.
 unfold branch;change (derives (matrix shift_above R (Succ B) (invoke Shift [k;t;u])::context 4 B G)
 (raise 4 (fact T (Succ W) Shift [k;t;u]))).
 unfold raise;rewrite fact_rename;cbn [map rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C shift_above R (Succ B) Shift [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [k;t;u] 0 eq_refl (here _ _)) as EK;
 pose proof (argument C shift_above R (Succ B) Shift [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [k;t;u] 1 eq_refl (here _ _)) as ET;
 pose proof (argument C shift_above R (Succ B) Shift [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [k;t;u] 2 eq_refl (here _ _)) as EU;
 pose proof (premise C shift_above R (Succ B) (invoke Shift [k;t;u]) 0 Natural [Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HA;
 pose proof (premise C shift_above R (Succ B) (invoke Shift [k;t;u]) 1 Natural [Var 3;Succ (Var 2)] ltac:(cbn;lia) eq_refl (here _ _)) as HZ;
 pose proof (and_left _ _ _ (tests C shift_above R (Succ B) (invoke Shift [k;t;u]) (here _ _))) as HG;
 assert (HD:derives C (Le (invoke Shift [Var 0;unary TVar (Var 1);unary TVar (Var 3)]) (up 4 D))) end.
 { eapply query_equal;[apply symmetry;exact EK|apply symmetry;exact ET|apply symmetry;exact EU|relax PB]. }
 cbn [nth] in EK,ET,EU.
 eapply three_equal;[exact EK|exact ET|exact EU|].
 eapply ArithmeticShiftConstructors.above;[relax PT| | |exact HG|].
 - eapply ArithmeticNaturalHeadRecovery.bounded;[relax PR|relax PT|apply ArithmeticScopePolynomialRecovery.numeral_cover;relax PC|exact HA|].
   eapply leaf_field;exact HD.
 - eapply ArithmeticNaturalHeadRecovery.bounded;[relax PR|relax PT|apply ArithmeticScopePolynomialRecovery.numeral_cover;relax PC|exact HZ|].
   eapply output_field;exact HD.
 - eapply transitive;[exact HD|apply ArithmeticScopePolynomialRecovery.data_cover;relax PC].
Defined.
End ArithmeticShiftHeadRecoveryLeaves.
Print Assumptions ArithmeticShiftHeadRecoveryLeaves.copy_branch.
Print Assumptions ArithmeticShiftHeadRecoveryLeaves.above_branch.
