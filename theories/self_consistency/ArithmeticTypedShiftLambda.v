(** An original Shift cannot create a lambda head. The conclusion uses
    subject-bounded shape, independent of the finite model carrier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticCheckerInversion ArithmeticArgumentPruning ArithmeticConstructorInversion ArithmeticHornCases ArithmeticClauseArguments
 ArithmeticFactTransport ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment.
Module ArithmeticTypedShiftLambda.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticConstructorInversion.ArithmeticConstructorInversion
 ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition shape_equal G t u (HE:derives G (Eq t u)) (HL:derives G (lambda t)) : derives G (lambda u).
Proof. pose proof (eq_subst G t u (lambda (Var 0))) as D;
 unfold inst in D;rewrite !lambda_subst in D;cbn [subst_term replace_zero] in D;exact (D HE HL). Defined.
Definition output_plan : plan Shift 2 TLam (selected Shift) [shift_binder TLam].
Proof. unfold selected;build_plan. Defined.
Definition output_branch G W T k t a b :
 branch (shift_binder TLam) G W T (Succ W) (invoke Shift [k;t;binary TLam a b]) (lambda t).
Proof.
 unfold branch,raise;rewrite lambda_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (shift_binder TLam) T (Succ W) Shift
  [Var 0;binary TLam (Var 1) (Var 2);binary TLam (Var 3) (Var 4)]
  [k;t;binary TLam a b] 1 eq_refl (here _ _)) as HE
 end.
 eapply shape_equal;[exact HE|apply ArithmeticTypedEnvironment.lambda_intro].
Defined.
Definition output G W T k t a b (HM:derives G (model W T (Succ W)))
 (HF:derives G (fact T (Succ W) Shift [k;t;binary TLam a b])) : derives G (lambda t).
Proof.
 pose proof (ArithmeticArgumentPruning.checker G Shift 2 TLam [shift_binder TLam] output_plan W T (Succ W)
  [k;t;binary TLam a b] (pair_term a b) eq_refl HM HF) as HV.
 eapply run;[|exact HV]. split;[apply output_branch|exact tt].
Defined.
Definition reflect G W T k t u (HM:derives G (model W T (Succ W)))
 (HF:derives G (fact T (Succ W) Shift [k;t;u])) (HL:derives G (lambda u)) : derives G (lambda t).
Proof.
 pose proof (push 2 u G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 2 u G _ HF) as PF;unfold raise in PF;rewrite fact_rename in PF;cbn [map] in PF.
 unfold lambda in HL;eapply eliminate;[|exact HL].
 unfold raise;rewrite lambda_rename.
 eapply output;[apply under;exact PM|].
 eapply ArithmeticFactTransport.transport;[|apply under;exact PF].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply here|exact tt]]].
Defined.
End ArithmeticTypedShiftLambda.
Print Assumptions ArithmeticTypedShiftLambda.reflect.
