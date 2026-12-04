(** Extract a literal ReadN certificate, bounded by its actual model carrier,
    from the stronger mass-supported readback result. No model or successful
    target computation is added as an assumption. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula
 ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticReadbackSupportSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticJointReadbackSetup ArithmeticJointReadbackData.
Module ArithmeticReadbackWitness.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments.
Definition witness V T n t v:=BEx V
 (ArithmeticNormalizedFacts.fact (shift_term T) (Succ (shift_term V))
 ArithmeticNormalizedProgram.ReadN [shift_term n;shift_term t;Var 0;shift_term v]).
Lemma witness_rename V T n t v rho : rename_formula rho (witness V T n t v)=
 witness (rename_term rho V) (rename_term rho T) (rename_term rho n) (rename_term rho t) (rename_term rho v).
Proof. unfold witness,BEx;cbn [rename_formula];rewrite ArithmeticNormalizedFacts.fact_rename;
 cbn [map rename_term];rewrite !rename_shift;reflexivity. Qed.
Definition introduce G V T n t v c
 (HR:derives G (ArithmeticNormalizedFacts.fact T (Succ V) ArithmeticNormalizedProgram.ReadN [n;t;c;v])) :
 derives G (witness V T n t v).
Proof.
 apply (ex_intro _ _ c);cbn [inst subst_formula subst_term replace_zero].
 unfold ArithmeticNormalizedFacts.fact.
 rewrite ArithmeticCheckerFacts.fact_subst;cbn [map subst_term replace_zero];
 rewrite !instantiate_shift_term;cbn [subst_term replace_zero].
 apply and_intro;[|exact HR].
 apply ArithmeticDiscreteOrder.reflects.
 exact (ArithmeticCheckerFacts.field_bound G T (Succ V) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;c;v] 2 HR).
Defined.
Definition project G C H V T n t v b
 (HR:derives G (ArithmeticReadbackSupportSyntax.certificate C H V T n t v b)) :
 derives G (witness V T n t v).
Proof.
 unfold ArithmeticReadbackSupportSyntax.certificate in HR.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HR].
 unfold ArithmeticQuantifierBlocks.raise;rewrite witness_rename.
 eapply introduce;eapply and_right;eapply and_right;apply here.
Defined.
Definition joint G P n t v b (HR:derives G (ArithmeticJointReadbackData.result P n t v b)) :
 derives G (witness (ArithmeticJointReadbackSetup.normal_bound P) (ArithmeticJointReadbackSetup.normal_table P) n t v).
Proof. exact (project G _ _ _ _ n t v b HR). Defined.
End ArithmeticReadbackWitness.
Print Assumptions ArithmeticReadbackWitness.project.
Print Assumptions ArithmeticReadbackWitness.joint.
