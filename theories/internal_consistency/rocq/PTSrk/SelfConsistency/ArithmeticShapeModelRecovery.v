(** Pure certificate shapes recover in any normalized least model covering
    the certificate code. Original tables and carrier order are irrelevant:
    every one of the nine clauses is rebuilt by bounded code induction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticFactTransport ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHornProofs ArithmeticClauseAssignments ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticStrongInduction.
Module ArithmeticShapeModelRecovery.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticNormalizedConstruction.ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.ArithmeticReadbackShapeSyntax.

Import ArithmeticStrongInduction.ArithmeticStrongInduction.
Definition limit D:=query WShape [D].
Lemma limit_rename D f : rename_term f (limit D)=limit (rename_term f D).
Proof. unfold limit,query;rewrite invoke_rename;reflexivity. Qed.
Lemma limit_subst D f : subst_term f (limit D)=limit (subst_term f D).
Proof. unfold limit,query;rewrite invoke_subst;reflexivity. Qed.
Definition field_cover G D Z (HC:derives G (Le (limit D) Z)) : derives G (Le D Z).
Proof. eapply transitive;[exact (call_field G (slot WShape) [D] 0)|exact HC]. Defined.
Definition head_cover G j c D Z (HB:derives G (Le c D))
 (HC:derives G (Le (limit D) Z)) : derives G (Le (query (target_op j) [c]) Z).
Proof.
 eapply transitive;[|exact HC].
 apply ArithmeticStructuralCallBounds.pair_monotone.
 - destruct j;apply ArithmeticNumeralDeductions.order;cbn;lia.
 - apply ArithmeticStructuralCallBounds.pair_monotone;[exact HB|apply reflexive].
Defined.
Definition point B T Z Q D j c:=Imp (shape B T j c) (Imp (Le c D) (shape Z Q j c)).
Definition joint B T Z Q D c:=And (point B T Z Q D Normal c)
 (And (point B T Z Q D Atomic c) (point B T Z Q D Weak c)).
Definition property B T Z Q D:=joint (shift_term B) (shift_term T) (shift_term Z) (shift_term Q) (shift_term D) (Var 0).
Lemma point_bounded B T Z Q D j c : bounded (point B T Z Q D j c).
Proof. apply bounded_imp;[apply ArithmeticNormalizedFacts.fact_bounded|apply bounded_imp;[constructor|apply ArithmeticNormalizedFacts.fact_bounded]]. Qed.
Lemma joint_bounded B T Z Q D c : bounded (joint B T Z Q D c).
Proof. apply bounded_and;[apply point_bounded|apply bounded_and;apply point_bounded]. Qed.
Lemma point_rename B T Z Q D j c f : rename_formula f (point B T Z Q D j c)=point (rename_term f B) (rename_term f T) (rename_term f Z) (rename_term f Q) (rename_term f D) j (rename_term f c).
Proof. unfold point;cbn [rename_formula];rewrite !shape_rename;reflexivity. Qed.
Lemma joint_rename B T Z Q D c f : rename_formula f (joint B T Z Q D c)=joint (rename_term f B) (rename_term f T) (rename_term f Z) (rename_term f Q) (rename_term f D) (rename_term f c).
Proof. unfold joint;cbn [rename_formula];rewrite !point_rename;reflexivity. Qed.
Lemma point_subst B T Z Q D j c f : subst_formula f (point B T Z Q D j c)=point (subst_term f B) (subst_term f T) (subst_term f Z) (subst_term f Q) (subst_term f D) j (subst_term f c).
Proof. unfold point;cbn [subst_formula];rewrite !shape_subst;reflexivity. Qed.
Lemma joint_subst B T Z Q D c f : subst_formula f (joint B T Z Q D c)=joint (subst_term f B) (subst_term f T) (subst_term f Z) (subst_term f Q) (subst_term f D) (subst_term f c).
Proof. unfold joint;cbn [subst_formula];rewrite !point_subst;reflexivity. Qed.
Lemma property_inst B T Z Q D c : inst c (property B T Z Q D)=joint B T Z Q D c.
Proof. unfold property,inst;rewrite joint_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename B T Z Q D f : rename_formula (lift_rename f) (property B T Z Q D)=property
 (rename_term f B) (rename_term f T) (rename_term f Z) (rename_term f Q) (rename_term f D).
Proof. unfold property;rewrite joint_rename,!rename_shift;reflexivity. Qed.
Lemma past_property B T Z Q D : past (property B T Z Q D)=before
 (property (shift_term B) (shift_term T) (shift_term Z) (shift_term Q) (shift_term D)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_joint G B T Z Q D j c (HP:derives G (joint B T Z Q D c))
 (HF:derives G (shape B T j c)) (HB:derives G (Le c D)) : derives G (shape Z Q j c).
Proof.
 assert (HJ:derives G (point B T Z Q D j c)) by
 (destruct j;[eapply and_left|eapply and_left;eapply and_right|eapply and_right;eapply and_right];exact HP).
 exact (imp_elim _ _ _ (imp_elim _ _ _ HJ HF) HB).
Defined.
Definition prior G B T Z Q D j c a (HP:derives G (before (property B T Z Q D) c))
 (HA:derives G (Le (Succ a) c)) (HF:derives G (shape B T j a))
 (HB:derives G (Le a D)) : derives G (shape Z Q j a).
Proof. pose proof (use_row G _ c a HP HA) as H;rewrite property_inst in H;exact (use_joint G B T Z Q D j a H HF HB). Defined.
Definition n_atomic_branch G B R m T Z U w Q D c
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U w Q (Succ Z)))
 (HC:derives G (Le (limit D) Z))
 (HP:derives G (before (property B T Z Q D) c)) (HB:derives G (Le c D)) :
 branch n_atomic G B R m T (Succ B) (query (target_op Normal) [c]) (shape Z Q Normal c).
Proof.
 pose proof (push 1 B G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalizedFacts.model_rename in PQ.
 pose proof (push 1 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 1 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 1 B G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB.
 unfold branch,raise;rewrite shape_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G n_atomic R m T (Succ B) (slot (target_op Normal)) [unary CVar (Var 0)] [c] 0 eq_refl (here _ _)) as EQcode;
 change (derives G (Eq (unary CVar (Var 0)) (up 1 c))) in EQcode;
 assert (BH:derives G (Le (unary CVar (Var 0)) (up 1 D))) by
 (eapply left_equality;[apply symmetry;exact EQcode|relax PB]) end.
 match goal with |-derives ?G _=>
 pose proof (recursive_premise G n_atomic R m T (Succ B) (query (target_op Normal) [c]) 0
 (slot (target_op Atomic)) [Var 0] ltac:(cbn;lia) eq_refl (here _ _)) as F0;
 assert (B0:derives G (Le (Var 0) (up 1 D))) by
 (eapply transitive;[apply forget_successor,ArithmeticPairDeductions.right_bound|exact BH]);
 assert (S0:derives G (shape (up 1 Z) (up 1 Q) Atomic (Var 0))) by
 (eapply prior;[relax PP|eapply right_equality;[exact EQcode|apply ArithmeticPairDeductions.right_bound]|exact F0|exact B0]) end.
 eapply ArithmeticReadbackShapeSyntax.transport;[exact EQcode|].
 eapply (ArithmeticNormalizedConstruction.instance _ n_atomic 0 (up 1 Z) (up 1 U) (up 1 w) (up 1 Q)
 (fun i=>Var i) (target_op Normal) [unary CVar (Var 0)]);
 [reflexivity|relax PQ| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|eapply head_cover;[exact BH|relax PC]].
 - intros i Hi;change (i<1) in Hi;destruct i as [|i];try lia.
   + eapply transitive;[exact B0|apply field_cover;relax PC].
 - match goal with |-derives ?G _=>change (derives G (And (inst (query (target_op Atomic) [Var 0]) (predicate (up 1 Q) (Succ (up 1 Z)))) (Eq Zero Zero))) end;rewrite !predicate_inst.
   apply and_intro;[exact S0|].
   apply eq_reflexivity.
Defined.
Definition n_lambda_branch G B R m T Z U w Q D c
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U w Q (Succ Z)))
 (HC:derives G (Le (limit D) Z))
 (HP:derives G (before (property B T Z Q D) c)) (HB:derives G (Le c D)) :
 branch n_lambda G B R m T (Succ B) (query (target_op Normal) [c]) (shape Z Q Normal c).
Proof.
 pose proof (push 2 B G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalizedFacts.model_rename in PQ.
 pose proof (push 2 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 2 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 2 B G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB.
 unfold branch,raise;rewrite shape_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G n_lambda R m T (Succ B) (slot (target_op Normal)) [binary CAbstraction (Var 0) (Var 1)] [c] 0 eq_refl (here _ _)) as EQcode;
 change (derives G (Eq (binary CAbstraction (Var 0) (Var 1)) (up 2 c))) in EQcode;
 assert (BH:derives G (Le (binary CAbstraction (Var 0) (Var 1)) (up 2 D))) by
 (eapply left_equality;[apply symmetry;exact EQcode|relax PB]) end.
 match goal with |-derives ?G _=>
 pose proof (recursive_premise G n_lambda R m T (Succ B) (query (target_op Normal) [c]) 0
 (slot (target_op Normal)) [Var 0] ltac:(cbn;lia) eq_refl (here _ _)) as F0;
 assert (B0:derives G (Le (Var 0) (up 2 D))) by
 (eapply transitive;[apply forget_successor,first_bound|exact BH]);
 assert (S0:derives G (shape (up 2 Z) (up 2 Q) Normal (Var 0))) by
 (eapply prior;[relax PP|eapply right_equality;[exact EQcode|apply first_bound]|exact F0|exact B0]) end.
 match goal with |-derives ?G _=>
 pose proof (recursive_premise G n_lambda R m T (Succ B) (query (target_op Normal) [c]) 1
 (slot (target_op Normal)) [Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as F1;
 assert (B1:derives G (Le (Var 1) (up 2 D))) by
 (eapply transitive;[apply forget_successor,second_bound|exact BH]);
 assert (S1:derives G (shape (up 2 Z) (up 2 Q) Normal (Var 1))) by
 (eapply prior;[relax PP|eapply right_equality;[exact EQcode|apply second_bound]|exact F1|exact B1]) end.
 eapply ArithmeticReadbackShapeSyntax.transport;[exact EQcode|].
 eapply (ArithmeticNormalizedConstruction.instance _ n_lambda 1 (up 2 Z) (up 2 U) (up 2 w) (up 2 Q)
 (fun i=>Var i) (target_op Normal) [binary CAbstraction (Var 0) (Var 1)]);
 [reflexivity|relax PQ| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|eapply head_cover;[exact BH|relax PC]].
 - intros i Hi;change (i<2) in Hi;destruct i as [|[|i]];try lia.
   + eapply transitive;[exact B0|apply field_cover;relax PC].
   + eapply transitive;[exact B1|apply field_cover;relax PC].
 - match goal with |-derives ?G _=>change (derives G (And (inst (query (target_op Normal) [Var 0]) (predicate (up 2 Q) (Succ (up 2 Z)))) (And (inst (query (target_op Normal) [Var 1]) (predicate (up 2 Q) (Succ (up 2 Z)))) (Eq Zero Zero)))) end;rewrite !predicate_inst.
   apply and_intro;[exact S0|].
   apply and_intro;[exact S1|].
   apply eq_reflexivity.
Defined.
Definition n_expand_branch G B R m T Z U w Q D c
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U w Q (Succ Z)))
 (HC:derives G (Le (limit D) Z))
 (HP:derives G (before (property B T Z Q D) c)) (HB:derives G (Le c D)) :
 branch n_expand G B R m T (Succ B) (query (target_op Normal) [c]) (shape Z Q Normal c).
Proof.
 pose proof (push 2 B G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalizedFacts.model_rename in PQ.
 pose proof (push 2 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 2 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 2 B G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB.
 unfold branch,raise;rewrite shape_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G n_expand R m T (Succ B) (slot (target_op Normal)) [binary CConversion (Var 0) (Var 1)] [c] 0 eq_refl (here _ _)) as EQcode;
 change (derives G (Eq (binary CConversion (Var 0) (Var 1)) (up 2 c))) in EQcode;
 assert (BH:derives G (Le (binary CConversion (Var 0) (Var 1)) (up 2 D))) by
 (eapply left_equality;[apply symmetry;exact EQcode|relax PB]) end.
 match goal with |-derives ?G _=>
 pose proof (recursive_premise G n_expand R m T (Succ B) (query (target_op Normal) [c]) 0
 (slot (target_op Weak)) [Var 0] ltac:(cbn;lia) eq_refl (here _ _)) as F0;
 assert (B0:derives G (Le (Var 0) (up 2 D))) by
 (eapply transitive;[apply forget_successor,first_bound|exact BH]);
 assert (S0:derives G (shape (up 2 Z) (up 2 Q) Weak (Var 0))) by
 (eapply prior;[relax PP|eapply right_equality;[exact EQcode|apply first_bound]|exact F0|exact B0]) end.
 match goal with |-derives ?G _=>
 pose proof (recursive_premise G n_expand R m T (Succ B) (query (target_op Normal) [c]) 1
 (slot (target_op Normal)) [Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as F1;
 assert (B1:derives G (Le (Var 1) (up 2 D))) by
 (eapply transitive;[apply forget_successor,second_bound|exact BH]);
 assert (S1:derives G (shape (up 2 Z) (up 2 Q) Normal (Var 1))) by
 (eapply prior;[relax PP|eapply right_equality;[exact EQcode|apply second_bound]|exact F1|exact B1]) end.
 eapply ArithmeticReadbackShapeSyntax.transport;[exact EQcode|].
 eapply (ArithmeticNormalizedConstruction.instance _ n_expand 2 (up 2 Z) (up 2 U) (up 2 w) (up 2 Q)
 (fun i=>Var i) (target_op Normal) [binary CConversion (Var 0) (Var 1)]);
 [reflexivity|relax PQ| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|eapply head_cover;[exact BH|relax PC]].
 - intros i Hi;change (i<2) in Hi;destruct i as [|[|i]];try lia.
   + eapply transitive;[exact B0|apply field_cover;relax PC].
   + eapply transitive;[exact B1|apply field_cover;relax PC].
 - match goal with |-derives ?G _=>change (derives G (And (inst (query (target_op Weak) [Var 0]) (predicate (up 2 Q) (Succ (up 2 Z)))) (And (inst (query (target_op Normal) [Var 1]) (predicate (up 2 Q) (Succ (up 2 Z)))) (Eq Zero Zero)))) end;rewrite !predicate_inst.
   apply and_intro;[exact S0|].
   apply and_intro;[exact S1|].
   apply eq_reflexivity.
Defined.
Definition a_sort_branch G B R m T Z U w Q D c
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U w Q (Succ Z)))
 (HC:derives G (Le (limit D) Z))
 (HP:derives G (before (property B T Z Q D) c)) (HB:derives G (Le c D)) :
 branch a_sort G B R m T (Succ B) (query (target_op Atomic) [c]) (shape Z Q Atomic c).
Proof.
 pose proof (push 0 B G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalizedFacts.model_rename in PQ.
 pose proof (push 0 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 0 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 0 B G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB.
 unfold branch,raise;rewrite shape_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G a_sort R m T (Succ B) (slot (target_op Atomic)) [atom TSort] [c] 0 eq_refl (here _ _)) as EQcode;
 change (derives G (Eq (atom TSort) (up 0 c))) in EQcode;
 assert (BH:derives G (Le (atom TSort) (up 0 D))) by
 (eapply left_equality;[apply symmetry;exact EQcode|relax PB]) end.
 eapply ArithmeticReadbackShapeSyntax.transport;[exact EQcode|].
 eapply (ArithmeticNormalizedConstruction.instance _ a_sort 3 (up 0 Z) (up 0 U) (up 0 w) (up 0 Q)
 (fun i=>Var i) (target_op Atomic) [atom TSort]);
 [reflexivity|relax PQ| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|eapply head_cover;[exact BH|relax PC]].
 - intros i Hi;change (i<0) in Hi;exfalso;lia.
 - apply eq_reflexivity.
Defined.
Definition a_variable_branch G B R m T Z U w Q D c
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U w Q (Succ Z)))
 (HC:derives G (Le (limit D) Z))
 (HP:derives G (before (property B T Z Q D) c)) (HB:derives G (Le c D)) :
 branch a_variable G B R m T (Succ B) (query (target_op Atomic) [c]) (shape Z Q Atomic c).
Proof.
 pose proof (push 0 B G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalizedFacts.model_rename in PQ.
 pose proof (push 0 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 0 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 0 B G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB.
 unfold branch,raise;rewrite shape_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G a_variable R m T (Succ B) (slot (target_op Atomic)) [atom TVar] [c] 0 eq_refl (here _ _)) as EQcode;
 change (derives G (Eq (atom TVar) (up 0 c))) in EQcode;
 assert (BH:derives G (Le (atom TVar) (up 0 D))) by
 (eapply left_equality;[apply symmetry;exact EQcode|relax PB]) end.
 eapply ArithmeticReadbackShapeSyntax.transport;[exact EQcode|].
 eapply (ArithmeticNormalizedConstruction.instance _ a_variable 4 (up 0 Z) (up 0 U) (up 0 w) (up 0 Q)
 (fun i=>Var i) (target_op Atomic) [atom TVar]);
 [reflexivity|relax PQ| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|eapply head_cover;[exact BH|relax PC]].
 - intros i Hi;change (i<0) in Hi;exfalso;lia.
 - apply eq_reflexivity.
Defined.
Definition a_product_branch G B R m T Z U w Q D c
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U w Q (Succ Z)))
 (HC:derives G (Le (limit D) Z))
 (HP:derives G (before (property B T Z Q D) c)) (HB:derives G (Le c D)) :
 branch a_product G B R m T (Succ B) (query (target_op Atomic) [c]) (shape Z Q Atomic c).
Proof.
 pose proof (push 2 B G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalizedFacts.model_rename in PQ.
 pose proof (push 2 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 2 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 2 B G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB.
 unfold branch,raise;rewrite shape_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G a_product R m T (Succ B) (slot (target_op Atomic)) [binary TPi (Var 0) (Var 1)] [c] 0 eq_refl (here _ _)) as EQcode;
 change (derives G (Eq (binary TPi (Var 0) (Var 1)) (up 2 c))) in EQcode;
 assert (BH:derives G (Le (binary TPi (Var 0) (Var 1)) (up 2 D))) by
 (eapply left_equality;[apply symmetry;exact EQcode|relax PB]) end.
 match goal with |-derives ?G _=>
 pose proof (recursive_premise G a_product R m T (Succ B) (query (target_op Atomic) [c]) 0
 (slot (target_op Normal)) [Var 0] ltac:(cbn;lia) eq_refl (here _ _)) as F0;
 assert (B0:derives G (Le (Var 0) (up 2 D))) by
 (eapply transitive;[apply forget_successor,first_bound|exact BH]);
 assert (S0:derives G (shape (up 2 Z) (up 2 Q) Normal (Var 0))) by
 (eapply prior;[relax PP|eapply right_equality;[exact EQcode|apply first_bound]|exact F0|exact B0]) end.
 match goal with |-derives ?G _=>
 pose proof (recursive_premise G a_product R m T (Succ B) (query (target_op Atomic) [c]) 1
 (slot (target_op Normal)) [Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as F1;
 assert (B1:derives G (Le (Var 1) (up 2 D))) by
 (eapply transitive;[apply forget_successor,second_bound|exact BH]);
 assert (S1:derives G (shape (up 2 Z) (up 2 Q) Normal (Var 1))) by
 (eapply prior;[relax PP|eapply right_equality;[exact EQcode|apply second_bound]|exact F1|exact B1]) end.
 eapply ArithmeticReadbackShapeSyntax.transport;[exact EQcode|].
 eapply (ArithmeticNormalizedConstruction.instance _ a_product 5 (up 2 Z) (up 2 U) (up 2 w) (up 2 Q)
 (fun i=>Var i) (target_op Atomic) [binary TPi (Var 0) (Var 1)]);
 [reflexivity|relax PQ| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|eapply head_cover;[exact BH|relax PC]].
 - intros i Hi;change (i<2) in Hi;destruct i as [|[|i]];try lia.
   + eapply transitive;[exact B0|apply field_cover;relax PC].
   + eapply transitive;[exact B1|apply field_cover;relax PC].
 - match goal with |-derives ?G _=>change (derives G (And (inst (query (target_op Normal) [Var 0]) (predicate (up 2 Q) (Succ (up 2 Z)))) (And (inst (query (target_op Normal) [Var 1]) (predicate (up 2 Q) (Succ (up 2 Z)))) (Eq Zero Zero)))) end;rewrite !predicate_inst.
   apply and_intro;[exact S0|].
   apply and_intro;[exact S1|].
   apply eq_reflexivity.
Defined.
Definition a_application_branch G B R m T Z U w Q D c
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U w Q (Succ Z)))
 (HC:derives G (Le (limit D) Z))
 (HP:derives G (before (property B T Z Q D) c)) (HB:derives G (Le c D)) :
 branch a_application G B R m T (Succ B) (query (target_op Atomic) [c]) (shape Z Q Atomic c).
Proof.
 pose proof (push 2 B G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalizedFacts.model_rename in PQ.
 pose proof (push 2 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 2 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 2 B G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB.
 unfold branch,raise;rewrite shape_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G a_application R m T (Succ B) (slot (target_op Atomic)) [binary TApp (Var 0) (Var 1)] [c] 0 eq_refl (here _ _)) as EQcode;
 change (derives G (Eq (binary TApp (Var 0) (Var 1)) (up 2 c))) in EQcode;
 assert (BH:derives G (Le (binary TApp (Var 0) (Var 1)) (up 2 D))) by
 (eapply left_equality;[apply symmetry;exact EQcode|relax PB]) end.
 match goal with |-derives ?G _=>
 pose proof (recursive_premise G a_application R m T (Succ B) (query (target_op Atomic) [c]) 0
 (slot (target_op Atomic)) [Var 0] ltac:(cbn;lia) eq_refl (here _ _)) as F0;
 assert (B0:derives G (Le (Var 0) (up 2 D))) by
 (eapply transitive;[apply forget_successor,first_bound|exact BH]);
 assert (S0:derives G (shape (up 2 Z) (up 2 Q) Atomic (Var 0))) by
 (eapply prior;[relax PP|eapply right_equality;[exact EQcode|apply first_bound]|exact F0|exact B0]) end.
 match goal with |-derives ?G _=>
 pose proof (recursive_premise G a_application R m T (Succ B) (query (target_op Atomic) [c]) 1
 (slot (target_op Normal)) [Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as F1;
 assert (B1:derives G (Le (Var 1) (up 2 D))) by
 (eapply transitive;[apply forget_successor,second_bound|exact BH]);
 assert (S1:derives G (shape (up 2 Z) (up 2 Q) Normal (Var 1))) by
 (eapply prior;[relax PP|eapply right_equality;[exact EQcode|apply second_bound]|exact F1|exact B1]) end.
 eapply ArithmeticReadbackShapeSyntax.transport;[exact EQcode|].
 eapply (ArithmeticNormalizedConstruction.instance _ a_application 6 (up 2 Z) (up 2 U) (up 2 w) (up 2 Q)
 (fun i=>Var i) (target_op Atomic) [binary TApp (Var 0) (Var 1)]);
 [reflexivity|relax PQ| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|eapply head_cover;[exact BH|relax PC]].
 - intros i Hi;change (i<2) in Hi;destruct i as [|[|i]];try lia.
   + eapply transitive;[exact B0|apply field_cover;relax PC].
   + eapply transitive;[exact B1|apply field_cover;relax PC].
 - match goal with |-derives ?G _=>change (derives G (And (inst (query (target_op Atomic) [Var 0]) (predicate (up 2 Q) (Succ (up 2 Z)))) (And (inst (query (target_op Normal) [Var 1]) (predicate (up 2 Q) (Succ (up 2 Z)))) (Eq Zero Zero)))) end;rewrite !predicate_inst.
   apply and_intro;[exact S0|].
   apply and_intro;[exact S1|].
   apply eq_reflexivity.
Defined.
Definition w_beta_branch G B R m T Z U w Q D c
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U w Q (Succ Z)))
 (HC:derives G (Le (limit D) Z))
 (HP:derives G (before (property B T Z Q D) c)) (HB:derives G (Le c D)) :
 branch w_beta G B R m T (Succ B) (query (target_op Weak) [c]) (shape Z Q Weak c).
Proof.
 pose proof (push 2 B G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalizedFacts.model_rename in PQ.
 pose proof (push 2 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 2 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 2 B G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB.
 unfold branch,raise;rewrite shape_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G w_beta R m T (Succ B) (slot (target_op Weak)) [binary SContract (Var 0) (Var 1)] [c] 0 eq_refl (here _ _)) as EQcode;
 change (derives G (Eq (binary SContract (Var 0) (Var 1)) (up 2 c))) in EQcode;
 assert (BH:derives G (Le (binary SContract (Var 0) (Var 1)) (up 2 D))) by
 (eapply left_equality;[apply symmetry;exact EQcode|relax PB]) end.
 match goal with |-derives ?G _=>
 pose proof (recursive_premise G w_beta R m T (Succ B) (query (target_op Weak) [c]) 0
 (slot (target_op Normal)) [Var 0] ltac:(cbn;lia) eq_refl (here _ _)) as F0;
 assert (B0:derives G (Le (Var 0) (up 2 D))) by
 (eapply transitive;[apply forget_successor,first_bound|exact BH]);
 assert (S0:derives G (shape (up 2 Z) (up 2 Q) Normal (Var 0))) by
 (eapply prior;[relax PP|eapply right_equality;[exact EQcode|apply first_bound]|exact F0|exact B0]) end.
 match goal with |-derives ?G _=>
 pose proof (recursive_premise G w_beta R m T (Succ B) (query (target_op Weak) [c]) 1
 (slot (target_op Normal)) [Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as F1;
 assert (B1:derives G (Le (Var 1) (up 2 D))) by
 (eapply transitive;[apply forget_successor,second_bound|exact BH]);
 assert (S1:derives G (shape (up 2 Z) (up 2 Q) Normal (Var 1))) by
 (eapply prior;[relax PP|eapply right_equality;[exact EQcode|apply second_bound]|exact F1|exact B1]) end.
 eapply ArithmeticReadbackShapeSyntax.transport;[exact EQcode|].
 eapply (ArithmeticNormalizedConstruction.instance _ w_beta 7 (up 2 Z) (up 2 U) (up 2 w) (up 2 Q)
 (fun i=>Var i) (target_op Weak) [binary SContract (Var 0) (Var 1)]);
 [reflexivity|relax PQ| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|eapply head_cover;[exact BH|relax PC]].
 - intros i Hi;change (i<2) in Hi;destruct i as [|[|i]];try lia.
   + eapply transitive;[exact B0|apply field_cover;relax PC].
   + eapply transitive;[exact B1|apply field_cover;relax PC].
 - match goal with |-derives ?G _=>change (derives G (And (inst (query (target_op Normal) [Var 0]) (predicate (up 2 Q) (Succ (up 2 Z)))) (And (inst (query (target_op Normal) [Var 1]) (predicate (up 2 Q) (Succ (up 2 Z)))) (Eq Zero Zero)))) end;rewrite !predicate_inst.
   apply and_intro;[exact S0|].
   apply and_intro;[exact S1|].
   apply eq_reflexivity.
Defined.
Definition w_function_branch G B R m T Z U w Q D c
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U w Q (Succ Z)))
 (HC:derives G (Le (limit D) Z))
 (HP:derives G (before (property B T Z Q D) c)) (HB:derives G (Le c D)) :
 branch w_function G B R m T (Succ B) (query (target_op Weak) [c]) (shape Z Q Weak c).
Proof.
 pose proof (push 1 B G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalizedFacts.model_rename in PQ.
 pose proof (push 1 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 1 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 1 B G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB.
 unfold branch,raise;rewrite shape_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G w_function R m T (Succ B) (slot (target_op Weak)) [unary SAppLeft (Var 0)] [c] 0 eq_refl (here _ _)) as EQcode;
 change (derives G (Eq (unary SAppLeft (Var 0)) (up 1 c))) in EQcode;
 assert (BH:derives G (Le (unary SAppLeft (Var 0)) (up 1 D))) by
 (eapply left_equality;[apply symmetry;exact EQcode|relax PB]) end.
 match goal with |-derives ?G _=>
 pose proof (recursive_premise G w_function R m T (Succ B) (query (target_op Weak) [c]) 0
 (slot (target_op Weak)) [Var 0] ltac:(cbn;lia) eq_refl (here _ _)) as F0;
 assert (B0:derives G (Le (Var 0) (up 1 D))) by
 (eapply transitive;[apply forget_successor,ArithmeticPairDeductions.right_bound|exact BH]);
 assert (S0:derives G (shape (up 1 Z) (up 1 Q) Weak (Var 0))) by
 (eapply prior;[relax PP|eapply right_equality;[exact EQcode|apply ArithmeticPairDeductions.right_bound]|exact F0|exact B0]) end.
 eapply ArithmeticReadbackShapeSyntax.transport;[exact EQcode|].
 eapply (ArithmeticNormalizedConstruction.instance _ w_function 8 (up 1 Z) (up 1 U) (up 1 w) (up 1 Q)
 (fun i=>Var i) (target_op Weak) [unary SAppLeft (Var 0)]);
 [reflexivity|relax PQ| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|eapply head_cover;[exact BH|relax PC]].
 - intros i Hi;change (i<1) in Hi;destruct i as [|i];try lia.
   + eapply transitive;[exact B0|apply field_cover;relax PC].
 - match goal with |-derives ?G _=>change (derives G (And (inst (query (target_op Weak) [Var 0]) (predicate (up 1 Q) (Succ (up 1 Z)))) (Eq Zero Zero))) end;rewrite !predicate_inst.
   apply and_intro;[exact S0|].
   apply eq_reflexivity.
Defined.
Definition point_step G B R m T Z U w Q D j c
 (MT:derives G (ArithmeticNormalizedFacts.model B R m T (Succ B)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U w Q (Succ Z)))
 (HC:derives G (Le (limit D) Z))
 (HP:derives G (before (property B T Z Q D) c))
 (HF:derives G (shape B T j c)) (HB:derives G (Le c D)) : derives G (shape Z Q j c).
Proof.
 eapply (ArithmeticNormalizedFacts.cases G (target_op j) B R m T (Succ B) [c]);[|exact MT|exact HF].
 destruct j.
 - split;[eapply n_atomic_branch;eassumption|].
   split;[eapply n_lambda_branch;eassumption|].
   split;[eapply n_expand_branch;eassumption|exact tt].
 - split;[eapply a_sort_branch;eassumption|].
   split;[eapply a_variable_branch;eassumption|].
   split;[eapply a_product_branch;eassumption|].
   split;[eapply a_application_branch;eassumption|exact tt].
 - split;[eapply w_beta_branch;eassumption|].
   split;[eapply w_function_branch;eassumption|exact tt].
Defined.
Definition all_recover G B R m T Z U w Q D
 (MT:derives G (ArithmeticNormalizedFacts.model B R m T (Succ B)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U w Q (Succ Z)))
 (HC:derives G (Le (limit D) Z)) : derives G (All (property B T Z Q D)).
Proof.
 apply course_of_values;[apply joint_bounded|].
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite ArithmeticNormalizedFacts.model_rename in PT.
 pose proof (renaming _ _ Datatypes.S MQ) as PQ;rewrite ArithmeticNormalizedFacts.model_rename in PQ.
 pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 apply all_intro,imp_intro.
 match goal with |-derives ?G _=>assert (PI:derives G (before
 (property (shift_term B) (shift_term T) (shift_term Z) (shift_term Q) (shift_term D)) (Var 0))) by
 (refine (eq_rect _ (fun A=>derives G A) _ _ (past_property B T Z Q D));apply here) end.
 unfold property,joint;apply and_intro;[|apply and_intro];do 2 apply imp_intro;
 (eapply point_step;[relax PT|relax PQ|relax PC|relax PI|apply under,here|apply here]).
Defined.
Definition recover G B R m T Z U w Q D j c
 (MT:derives G (ArithmeticNormalizedFacts.model B R m T (Succ B)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U w Q (Succ Z)))
 (HC:derives G (Le (limit D) Z))
 (HF:derives G (shape B T j c)) (HB:derives G (Le c D)) : derives G (shape Z Q j c).
Proof.
 pose proof (all_elim G _ c (all_recover G B R m T Z U w Q D MT MQ HC)) as HP;rewrite property_inst in HP.
 exact (use_joint G B T Z Q D j c HP HF HB).
Defined.
End ArithmeticShapeModelRecovery.
Print Assumptions ArithmeticShapeModelRecovery.all_recover.
Print Assumptions ArithmeticShapeModelRecovery.recover.
