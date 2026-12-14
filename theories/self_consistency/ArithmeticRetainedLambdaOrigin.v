(** A lambda in a retained environment comes from an actual earlier typing
    origin, not from its fresh-variable alternative. Its source term is also
    a lambda, since the literal offset rules preserve constructor heads. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticClauseRenaming ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypedShiftLambda
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeArgumentPruning
 ArithmeticOffsetShiftProgram ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin ArithmeticFixedOriginSyntax
 ArithmeticRetainedTypingSupport ArithmeticPrefixVariableOperations.
Module ArithmeticRetainedLambdaOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticRelativeArgumentPruning.ArithmeticRelativeArgumentPruning.
Definition output_plan:plan Shift 3 TLam ArithmeticOffsetShiftProgram.program [ArithmeticOffsetShiftProgram.node_rule LamNode].
Proof.
 do 4 (eapply discard;[reflexivity|reflexivity|cbn;lia|]).
 apply keep;eapply discard;[reflexivity|reflexivity|cbn;lia|apply done].
Defined.
Definition output_branch G W R m T z k d t a b:
 branch (ArithmeticOffsetShiftProgram.node_rule LamNode) G W R m T z (invoke Shift [k;d;t;binary TLam a b]) (lambda t).
Proof.
 unfold branch,raise;rewrite lambda_rename.
 match goal with |-derives ?J _=>pose proof (argument J (ArithmeticOffsetShiftProgram.node_rule LamNode) R m T z Shift
  [Var 0;Var 1;binary TLam (Var 2) (Var 3);binary TLam (Var 4) (Var 5)] [k;d;t;binary TLam a b]
  2 eq_refl (here _ _)) as e end.
 eapply ArithmeticTypedShiftLambda.shape_equal;[exact e|apply ArithmeticTypedEnvironment.lambda_intro].
Defined.
Definition offset_output G W R m T z k d t a b
 (M:derives G (ArithmeticOffsetShiftProgram.model W R m T z))
 (H:derives G (fact T z Shift [k;d;t;binary TLam a b])):derives G (lambda t).
Proof.
 assert (view:derives G (program_at [ArithmeticOffsetShiftProgram.node_rule LamNode] W R m T z (invoke Shift [k;d;t;binary TLam a b]))).
 { eapply prune;[apply output_plan|reflexivity|].
   eapply member_instance;[exact M|exact (and_left _ _ _ H)|exact (and_right _ _ _ H)]. }
 eapply run;[|exact view];split;[apply output_branch|exact tt].
Defined.
Definition reflect G W R m T z k d t u
 (M:derives G (ArithmeticOffsetShiftProgram.model W R m T z))
 (H:derives G (fact T z Shift [k;d;t;u])) (L:derives G (lambda u)):derives G (lambda t).
Proof.
 pose proof (push 2 u G _ M) as mm;unfold raise in mm;rewrite ArithmeticOffsetShiftProgram.model_rename in mm.
 pose proof (push 2 u G _ H) as hh;unfold raise in hh;rewrite fact_rename in hh;cbn [map] in hh.
 unfold lambda in L;eapply eliminate;[|exact L];unfold raise;rewrite lambda_rename.
 eapply offset_output;[apply under;exact mm|].
 eapply ArithmeticFactTransport.transport;[|apply under;exact hh].
 do 3 (split;[apply eq_reflexivity|]);split;[apply here|exact tt].
Defined.
Definition fixed G P L m D d n E u V (H:derives G (ArithmeticRetainedTypingSupport.support P L m D d n E u V))
 (head:derives G (lambda u)):derives G (ArithmeticFixedOriginSyntax.entry P m D d u V).
Proof.
 eapply or_elim;[exact H|apply here|].
 apply false_elim;eapply imp_elim;[eapply ArithmeticPrefixVariableOperations.not_lambda;apply here|apply under;exact head].
Defined.
Definition point P m D d u V t A:=And (ArithmeticFixedOriginSyntax.point P m D d u V t A) (lambda t).
Definition result P m D d u V:=exists_block 2 (ArithmeticTypingOffsetParameters.src_bound P)
 (point (ArithmeticTypingOffsetParameters.up_parameters 2 P) (ArithmeticClauseFormula.up 2 m) (ArithmeticClauseFormula.up 2 D)
 (ArithmeticClauseFormula.up 2 d) (ArithmeticClauseFormula.up 2 u) (ArithmeticClauseFormula.up 2 V) (Var 1) (Var 0)).
Lemma point_ren P m D d u V t A f:rename_formula f (point P m D d u V t A)=point
 (ArithmeticTypingOffsetParameters.rename_parameters f P) (rename_term f m) (rename_term f D) (rename_term f d)
 (rename_term f u) (rename_term f V) (rename_term f t) (rename_term f A).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticFixedOriginSyntax.point_rename,lambda_rename;reflexivity. Qed.
Lemma point_sub P m D d u V t A f:subst_formula f (point P m D d u V t A)=point
 (ArithmeticTypingOffsetParameters.subst_parameters f P) (subst_term f m) (subst_term f D) (subst_term f d)
 (subst_term f u) (subst_term f V) (subst_term f t) (subst_term f A).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticFixedOriginSyntax.point_subst,lambda_subst;reflexivity. Qed.
Lemma result_ren P m D d u V f:rename_formula f (result P m D d u V)=result
 (ArithmeticTypingOffsetParameters.rename_parameters f P) (rename_term f m) (rename_term f D) (rename_term f d) (rename_term f u) (rename_term f V).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,ArithmeticTypingOffsetParameters.up_parameters_rename,
 !ArithmeticBoundedClauseSyntax.up_rename;cbn [rename_term ArithmeticClauseRenaming.lift_many lift_rename];reflexivity. Qed.
Lemma result_sub P m D d u V f:subst_formula f (result P m D d u V)=result
 (ArithmeticTypingOffsetParameters.subst_parameters f P) (subst_term f m) (subst_term f D) (subst_term f d) (subst_term f u) (subst_term f V).
Proof. unfold result;rewrite ArithmeticGroundHornSyntax.block_subst,point_sub,ArithmeticTypingOffsetParameters.up_parameters_subst,
 !ArithmeticGroundHornSyntax.lifted_up;cbn [subst_term ArithmeticGroundHornSyntax.lifts lift_subst];reflexivity. Qed.
Definition values G P m D d u V x Y (eu:derives G (Eq u x)) (ev:derives G (Eq V Y))
 (h:derives G (result P m D d u V)):derives G (result P m D d x Y).
Proof.
 assert (h1:derives G (result P m D d x V)).
 { pose proof (eq_subst G u x (result (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P)
   (shift_term m) (shift_term D) (shift_term d) (Var 0) (shift_term V))) as move.
   unfold inst in move;rewrite !result_sub,!ArithmeticTypingOffsetParameters.parameters_inst,!instantiate_shift_term in move;
   cbn [subst_term replace_zero] in move;exact (move eu h). }
 pose proof (eq_subst G V Y (result (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P)
  (shift_term m) (shift_term D) (shift_term d) (shift_term x) (Var 0))) as move.
 unfold inst in move;rewrite !result_sub,!ArithmeticTypingOffsetParameters.parameters_inst,!instantiate_shift_term in move;
 cbn [subst_term replace_zero] in move;exact (move ev h1).
Defined.
Definition recover G P L m D d n E u V (M:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (H:derives G (ArithmeticRetainedTypingSupport.support P L m D d n E u V)) (head:derives G (lambda u)):
 derives G (result P m D d u V).
Proof.
 pose proof (ArithmeticTypingOffsetModels.substitution_conditions G P M) as submodel.
 pose proof (and_left _ _ _ (and_right _ _ _ submodel)) as coherence.
 pose proof (push 2 (ArithmeticTypingOffsetParameters.src_bound P) G _ coherence) as mm;unfold raise in mm;
 rewrite ArithmeticOffsetShiftCoherenceSetup.conditions_rename in mm.
 pose proof (push 2 (ArithmeticTypingOffsetParameters.src_bound P) G _ head) as ll;unfold raise in ll;rewrite lambda_rename in ll.
 unfold result;eapply ArithmeticBoundedBlockMapping.map_block;[|exact (fixed G P L m D d n E u V H head)].
 apply and_intro;[apply here|].
 eapply reflect.
 - eapply ArithmeticOffsetShiftCoherenceSetup.offset_model;apply under;exact mm.
 - eapply and_left;eapply and_right;apply here.
 - apply under;exact ll.
Defined.
End ArithmeticRetainedLambdaOrigin.
Print Assumptions ArithmeticRetainedLambdaOrigin.reflect.
Print Assumptions ArithmeticRetainedLambdaOrigin.recover.
