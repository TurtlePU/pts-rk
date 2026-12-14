(** Internal bounded source-environment induction: any two actual corresponding lookups yield an original ReadN certificate within the stored entry bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticEnvironmentReadbackLookupSyntax ArithmeticEnvironmentReadbackProgram ArithmeticEnvironmentReadbackView ArithmeticEnvironmentLookupViews ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticEnvironmentReadbackLookupValues ArithmeticHornProofs.
Module ArithmeticEnvironmentReadbackLookup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticEnvironmentReadbackLookupSyntax.ArithmeticEnvironmentReadbackLookupSyntax ArithmeticEnvironmentReadbackLookupValues.ArithmeticEnvironmentReadbackLookupValues ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition clause (step:bool):=if step then ArithmeticHereditaryProgram.get_successor else ArithmeticHereditaryProgram.get_zero.
Lemma head_exact step : ArithmeticHornProofs.head (body (clause step))=
 ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvGet [binary GExtend (Var 0) (Var 1);entry_index step (Var 2);entry_source step (Var 1) (Var 3)].
Proof. destruct step;reflexivity. Qed.
Definition point_case G step P E n F b i t v (HM:derives G (conditions P))
 (HP:derives G (before (property P) E)) (HE:derives G (reads P n E F b)) (HF:derives G (lookup P F i v)) :
 branch (clause step) G (get_bound P) (syntax_table P) (syntax_width P) (get_table P) (Succ (get_bound P))
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvGet [E;i;t]) (certificate P n b t v).
Proof.
 unfold branch;set (m:=local_count (body (clause step))) in *.
 pose proof (push m (get_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push m (get_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push m (get_bound P) G _ HE) as PE;unfold raise in PE;rewrite reads_rename in PE.
 pose proof (push m (get_bound P) G _ HF) as PF;unfold raise in PF;rewrite lookup_rename in PF.
 unfold raise;rewrite certificate_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (clause step) (syntax_table P) (syntax_width P) (get_table P) (Succ (get_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet)
 [binary GExtend (Var 0) (Var 1);entry_index step (Var 2);entry_source step (Var 1) (Var 3)] [E;i;t] 0 (head_exact step) (here _ _)) as EE;
 pose proof (argument C (clause step) (syntax_table P) (syntax_width P) (get_table P) (Succ (get_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet)
 [binary GExtend (Var 0) (Var 1);entry_index step (Var 2);entry_source step (Var 1) (Var 3)] [E;i;t] 1 (head_exact step) (here _ _)) as EI;
 pose proof (argument C (clause step) (syntax_table P) (syntax_width P) (get_table P) (Succ (get_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet)
 [binary GExtend (Var 0) (Var 1);entry_index step (Var 2);entry_source step (Var 1) (Var 3)] [E;i;t] 2 (head_exact step) (here _ _)) as ET
 end.
 cbn [nth] in EE,EI,ET.
 eapply input_equal;[exact ET|].
 eapply (at_extension _ step (up_parameters m P) (up m n) (Var 0) (Var 1) (up m F) (up m b) (Var 2) (Var 3) (up m v)).
 - relax PM.
 - eapply prior_value;[relax PP|eapply right_equality;[exact EE|apply first_bound]].
 - destruct step;cbn [tail_lookup].
   + match goal with |-derives ?C _=>exact (recursive_premise C ArithmeticHereditaryProgram.get_successor (syntax_table P) (syntax_width P) (get_table P) (Succ (get_bound P))
     (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvGet [E;i;t]) 0 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet) [Var 0;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) end.
   + apply eq_reflexivity.
 - eapply transport;[|relax PF];split;[apply eq_reflexivity|split;[apply symmetry;exact EI|split;[apply eq_reflexivity|exact tt]]].
 - eapply transport;[|relax PE];split;[apply eq_reflexivity|split;[apply symmetry;exact EE|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition point_step G P E n F b i t v (HM:derives G (conditions P))
 (HP:derives G (before (property P) E)) (HE:derives G (reads P n E F b))
 (HT:derives G (lookup P E i t)) (HV:derives G (lookup P F i v)) : derives G (certificate P n b t v).
Proof. eapply ArithmeticHereditaryFacts.cases;[|exact (lookup_model G P HM)|exact HT];
 split;[exact (point_case G false P E n F b i t v HM HP HE HV)|split;[exact (point_case G true P E n F b i t v HM HP HE HV)|exact tt]]. Defined.
Definition at_step G P E (HM:derives G (conditions P)) (HP:derives G (before (property P) E)) : derives G (at_code P E).
Proof.
 pose proof (push 6 (range P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 6 (range P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 3 apply imp_intro.
 eapply point_step;[relax PM|relax PP|apply under,under,here|apply under,here|apply here]. Defined.
Definition all_lookup G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[relax PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P)) end;apply here. Defined.
Definition entry_readback G P E n F b i t v (HM:derives G (conditions P))
 (HE:derives G (reads P n E F b)) (HT:derives G (lookup P E i t)) (HV:derives G (lookup P F i v)) : derives G (certificate P n b t v).
Proof.
 pose proof (all_elim G _ E (all_lookup G P HM)) as HP;rewrite property_inst in HP.
 exact (use_at G P E n F b i t v HP HE HT HV). Defined.
Definition universal P : derives [] (Imp (conditions P) (All (property P))).
Proof. apply imp_intro,all_lookup,here. Defined.

End ArithmeticEnvironmentReadbackLookup.
