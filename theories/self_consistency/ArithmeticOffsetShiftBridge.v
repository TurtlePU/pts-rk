(** Construct zero-offset identity facts and adjacent offset witnesses from
    original Scope. Their link is the original Shift, in one completion carrier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCoherenceSetup ArithmeticCallBounds ArithmeticInterchangeCarrier ArithmeticOffsetShiftCases ArithmeticShiftConstructors ArithmeticArgumentPruning ArithmeticIndexOffset ArithmeticOffsetShiftIndexSyntax ArithmeticOffsetShiftIndexView ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftCoherenceOperations ArithmeticOffsetShiftCoherence ArithmeticOffsetShiftZero ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftTotality ArithmeticWitnessAssignments.
Module ArithmeticOffsetShiftBridge.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticOffsetShiftCoherenceSyntax.ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftCoherenceOperations.ArithmeticOffsetShiftCoherenceOperations.
Definition zero_fact G P B A n k t (HM:derives G (conditions P))
 (MA:derives G (model B A (Succ B))) (HC:derives G (Le (ArithmeticOffsetShiftEnvelopes.limit B) (offset_bound P)))
 (HK:derives G (Le k n)) (HF:derives G (fact A (Succ B) Scope [n;t])) : derives G (renamed P k Zero t t).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 eapply ex_elim;[exact (ArithmeticOffsetShiftTotality.shift_total G B A (offset_bound P) (syntax_table P) (offset_table P) Zero n k t
 MA (original_model G P HM) (offset_model G P HM) HC (ArithmeticOrderDeductions.zero _ _) HK HF)|].
 unfold shift_formula;rewrite renamed_rename.
 match goal with |-derives ?C _=>assert (HZ:derives C (renamed (rename_parameters Datatypes.S P) (shift_term k) Zero (shift_term t) (Var 0))) end.
 - eapply and_right;eapply and_right;apply here.
 - eapply transport;[|exact HZ].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[|exact tt]]]].
   exact (ArithmeticOffsetShiftZero.zero_identity _ _ _ _ _ (under _ _ _ PM) HZ).
Defined.
Definition one_shift G P B A n k t u (HM:derives G (conditions P))
 (MA:derives G (model B A (Succ B))) (HC:derives G (Le (ArithmeticOffsetShiftEnvelopes.limit B) (offset_bound P)))
 (HK:derives G (Le k n)) (HF:derives G (fact A (Succ B) Scope [n;t]))
 (HU:derives G (renamed P k (Succ Zero) t u)) : derives G (shifted P k t u).
Proof. exact (ArithmeticOffsetShiftCoherence.adjacent G P k Zero t t u HM (zero_fact G P B A n k t HM MA HC HK HF) HU). Defined.
Definition step_point P k d t u v:=And (renamed P k d t u) (And (renamed P k (Succ d) t v) (shifted P k u v)).
Definition step P k d t:=exists_block 2 (offset_bound P)
 (step_point (up_parameters 2 P) (up 2 k) (up 2 d) (up 2 t) (Var 1) (Var 0)).
Lemma step_point_bounded P k d t u v : bounded (step_point P k d t u v).
Proof. unfold step_point,renamed,shifted;apply bounded_and;[apply fact_bounded|apply bounded_and;apply fact_bounded]. Qed.
Lemma step_bounded P k d t : bounded (step P k d t).
Proof. apply exists_bounded,step_point_bounded. Qed.
Lemma step_point_rename P k d t u v f : rename_formula f (step_point P k d t u v)=
 step_point (rename_parameters f P) (rename_term f k) (rename_term f d) (rename_term f t) (rename_term f u) (rename_term f v).
Proof. unfold step_point;cbn [rename_formula];rewrite !renamed_rename,shifted_rename;reflexivity. Qed.
Lemma step_point_subst P k d t u v f : subst_formula f (step_point P k d t u v)=
 step_point (subst_parameters f P) (subst_term f k) (subst_term f d) (subst_term f t) (subst_term f u) (subst_term f v).
Proof. unfold step_point;cbn [subst_formula];rewrite !renamed_subst,shifted_subst;reflexivity. Qed.
Lemma step_rename P k d t f : rename_formula f (step P k d t)=step (rename_parameters f P) (rename_term f k) (rename_term f d) (rename_term f t).
Proof. unfold step;rewrite block_rename,step_point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Definition introduce_step G P k d t u v (HM:derives G (conditions P))
 (HU:derives G (renamed P k d t u)) (HV:derives G (renamed P k (Succ d) t v)) : derives G (step P k d t).
Proof.
 unfold step;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>v|_=>u end)).
 - intros [|[|z]] Hz;try lia;[exact (renamed_field G P k (Succ d) t v 3 HV)|exact (renamed_field G P k d t u 3 HU)].
 - rewrite step_point_subst,parameters_assign,!assign_up;cbn [subst_term].
   apply and_intro;[exact HU|apply and_intro;[exact HV|exact (ArithmeticOffsetShiftCoherence.adjacent G P k d t u v HM HU HV)]].
Defined.
Definition after_first G P B A n k d t u (HM:derives G (conditions P))
 (MA:derives G (model B A (Succ B))) (HC:derives G (Le (ArithmeticOffsetShiftEnvelopes.limit B) (offset_bound P)))
 (HD:derives G (Le (Succ d) B)) (HK:derives G (Le k n)) (HF:derives G (fact A (Succ B) Scope [n;t]))
 (HU:derives G (renamed P k d t u)) : derives G (step P k d t).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HU) as PU;rewrite renamed_rename in PU.
 eapply ex_elim;[exact (ArithmeticOffsetShiftTotality.shift_total G B A (offset_bound P) (syntax_table P) (offset_table P) (Succ d) n k t
 MA (original_model G P HM) (offset_model G P HM) HC HD HK HF)|].
 unfold shift_formula;rewrite step_rename.
 eapply introduce_step;[apply under;exact PM|apply under;exact PU|eapply and_right;eapply and_right;apply here].
Defined.
Definition construct_step G P B A n k d t (HM:derives G (conditions P))
 (MA:derives G (model B A (Succ B))) (HC:derives G (Le (ArithmeticOffsetShiftEnvelopes.limit B) (offset_bound P)))
 (HD:derives G (Le (Succ d) B)) (HK:derives G (Le k n)) (HF:derives G (fact A (Succ B) Scope [n;t])) : derives G (step P k d t).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S MA) as PA;rewrite model_rename in PA.
 pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite ArithmeticOffsetShiftEnvelopes.limit_rename in PC.
 pose proof (renaming _ _ Datatypes.S HD) as PD.
 pose proof (renaming _ _ Datatypes.S HK) as PK.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite fact_rename in PF;cbn [map] in PF.
 eapply ex_elim;[exact (ArithmeticOffsetShiftTotality.shift_total G B A (offset_bound P) (syntax_table P) (offset_table P) d n k t
 MA (original_model G P HM) (offset_model G P HM) HC (ArithmeticCallBounds.forget_successor _ _ _ HD) HK HF)|].
 unfold shift_formula;rewrite step_rename.
 eapply after_first;[apply under;exact PM|apply under;exact PA|apply under;exact PC|apply under;exact PD|apply under;exact PK|apply under;exact PF|eapply and_right;eapply and_right;apply here].
Defined.
End ArithmeticOffsetShiftBridge.
Print Assumptions ArithmeticOffsetShiftBridge.zero_fact.
Print Assumptions ArithmeticOffsetShiftBridge.one_shift.
Print Assumptions ArithmeticOffsetShiftBridge.construct_step.
