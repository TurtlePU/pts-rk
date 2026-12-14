(** Recover annotated input children from the original Shift graph in aligned mode; mapped mode uses literal equality. Both modes invoke the same raw node proofs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ArithmeticRawReplacementRenamingMode StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementProgram ArithmeticRawReplacementFunctionNodes ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalityMode ArithmeticRawReplacementRenamingSyntax ArithmeticRawReplacementRenamingNodes ArithmeticShiftNodeView.
Module ArithmeticRawReplacementRenamingNodeInputs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalityMode.ArithmeticHereditaryNaturalityMode ArithmeticRawReplacementFunctionNodes.ArithmeticRawReplacementFunctionNodes ArithmeticRawReplacementRenamingSyntax.ArithmeticRawReplacementRenamingSyntax.
Section Cutoff.
Variable same : bool.
Local Abbreviation environment := (ArithmeticRawReplacementRenamingMode.environment same).
Local Abbreviation input := (ArithmeticRawReplacementRenamingMode.input same).
Local Abbreviation environment_rename := (ArithmeticRawReplacementRenamingMode.environment_rename same).
Local Abbreviation environment_subst := (ArithmeticRawReplacementRenamingMode.environment_subst same).
Local Abbreviation input_rename := (ArithmeticRawReplacementRenamingMode.input_rename same).
Local Abbreviation input_subst := (ArithmeticRawReplacementRenamingMode.input_subst same).
Local Abbreviation environment_bounded := (ArithmeticRawReplacementRenamingSyntax.environment_bounded same).
Local Abbreviation input_bounded := (ArithmeticRawReplacementRenamingSyntax.input_bounded same).
Local Abbreviation point := (ArithmeticRawReplacementRenamingSyntax.point same).
Local Abbreviation one_at := (ArithmeticRawReplacementRenamingSyntax.one_at same).
Local Abbreviation at_code := (ArithmeticRawReplacementRenamingSyntax.at_code same).
Local Abbreviation property := (ArithmeticRawReplacementRenamingSyntax.property same).
Local Abbreviation point_bounded := (ArithmeticRawReplacementRenamingSyntax.point_bounded same).
Local Abbreviation point_rename := (ArithmeticRawReplacementRenamingSyntax.point_rename same).
Local Abbreviation point_subst := (ArithmeticRawReplacementRenamingSyntax.point_subst same).
Local Abbreviation one_bounded := (ArithmeticRawReplacementRenamingSyntax.one_bounded same).
Local Abbreviation one_rename := (ArithmeticRawReplacementRenamingSyntax.one_rename same).
Local Abbreviation one_subst := (ArithmeticRawReplacementRenamingSyntax.one_subst same).
Local Abbreviation at_bounded := (ArithmeticRawReplacementRenamingSyntax.at_bounded same).
Local Abbreviation at_rename := (ArithmeticRawReplacementRenamingSyntax.at_rename same).
Local Abbreviation at_subst := (ArithmeticRawReplacementRenamingSyntax.at_subst same).
Local Abbreviation property_inst := (ArithmeticRawReplacementRenamingSyntax.property_inst same).
Local Abbreviation property_rename := (ArithmeticRawReplacementRenamingSyntax.property_rename same).
Local Abbreviation past_property := (ArithmeticRawReplacementRenamingSyntax.past_property same).
Local Abbreviation one_use := (ArithmeticRawReplacementRenamingSyntax.one_use same).
Local Abbreviation use_at := (ArithmeticRawReplacementRenamingSyntax.use_at same).
Local Abbreviation prior_value := (ArithmeticRawReplacementRenamingSyntax.prior_value same).
Local Abbreviation binder_value := (ArithmeticRawReplacementRenamingNodes.binder_value same).
Local Abbreviation application_value := (ArithmeticRawReplacementRenamingNodes.application_value same).

Definition kind (lam:bool):=if lam then LamNode else PiNode.
Lemma kind_tag lam : tag (kind lam)=binder_tag lam.
Proof. destruct lam;reflexivity. Qed.
Lemma kind_next lam k : next (kind lam) k=Succ k.
Proof. destruct lam;reflexivity. Qed.
Definition binder_result G mode P T lam n E X a b x y k F s v
 (HM:derives G (conditions P)) (HR:derives G (model P T))
 (HA:derives G (at_code P T a)) (HB:derives G (at_code P T b))
 (RA:derives G (replaced P T n E a x))
 (RS:derives G (raw P T ArithmeticRawReplacementProgram.Map [E;X]))
 (RB:derives G (replaced P T (Succ n) (lifted X) b y))
 (BV:derives G (Le (binary (binder_tag lam) x y) (worker_bound P))) (HK:derives G (Le k n))
 (HE:derives G (environment mode P k E F))
 (HI:derives G (input mode P k (binary (binder_tag lam) a b) s))
 (HT:derives G (replaced P T (Succ n) F s v)) : derives G (shifted P k (binary (binder_tag lam) x y) v).
Proof.
 destruct mode.
 - pose proof (push 2 (completion_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
   pose proof (push 2 (completion_bound P) G _ HR) as PR;unfold raise in PR;rewrite model_rename in PR.
   pose proof (push 2 (completion_bound P) G _ HA) as PA;unfold raise in PA;rewrite at_rename in PA.
   pose proof (push 2 (completion_bound P) G _ HB) as PB;unfold raise in PB;rewrite at_rename in PB.
   pose proof (push 2 (completion_bound P) G _ RA) as PRA;unfold raise in PRA;rewrite replaced_rename in PRA.
   pose proof (push 2 (completion_bound P) G _ RB) as PRB;unfold raise in PRB;rewrite replaced_rename in PRB;cbn [rename_term] in PRB;rewrite lifted_rename in PRB.
   pose proof (push 2 (completion_bound P) G _ BV) as PV;unfold raise in PV;cbn [rename_formula] in PV;rewrite binary_rename in PV.
   pose proof (push 2 (completion_bound P) G _ HK) as PK;unfold raise in PK;cbn [rename_formula] in PK.
   pose proof (push 2 (completion_bound P) G _ HE) as PE;unfold raise in PE;rewrite environment_rename in PE.
   pose proof (push 2 (completion_bound P) G _ HT) as PT;unfold raise in PT;rewrite replaced_rename in PT;cbn [rename_term] in PT.
   pose proof (push 2 (completion_bound P) G _ RS) as PRS;unfold raise in PRS;rewrite raw_rename in PRS;cbn [List.map] in PRS.
   assert (HV:derives G (ArithmeticShiftNodeView.result (kind lam) (completion_bound P) (completion_table P) (ArithmeticRawReplacementRenamingMode.cut same k) a b s)).
   { eapply ArithmeticShiftNodeView.node_view;[exact (completion_model G P HM)|rewrite kind_tag;exact HI]. }
   unfold ArithmeticShiftNodeView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
   unfold raise;rewrite shifted_rename,binary_rename.
   unfold ArithmeticShiftNodeView.point;unfold up;rewrite ArithmeticRawReplacementRenamingMode.cut_rename.
   rewrite kind_tag,kind_next.
   match goal with |-derives (?A::?C) _=>
   pose proof (and_left _ _ _ (here C A)) as EQ;
   pose proof (and_left _ _ _ (and_right _ _ _ (here C A))) as SA;
   pose proof (and_right _ _ _ (and_right _ _ _ (here C A))) as SB end.
   eapply ((ArithmeticRawReplacementRenamingNodes.binder_value same) _ (up_parameters 2 P) (up 2 T) true lam (up 2 n) (up 2 E) (up 2 X) (up 2 a) (up 2 b) (up 2 x) (up 2 y) (up 2 k) (up 2 F) (Var 1) (Var 0) (up 2 v));
   [apply under;exact PM|apply under;exact PR|apply under;exact PA|apply under;exact PB|apply under;exact PRA|apply under;exact PRS|apply under;exact PRB|apply under;exact PV|apply under;exact PK|apply under;exact PE|exact SA|unfold ArithmeticRawReplacementRenamingMode.input;rewrite ?ArithmeticRawReplacementRenamingMode.cut_successor;exact SB|].
   eapply (ArithmeticFactTransport.transport _ _ _ (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Succ (up 2 n);up 2 F;up 2 s;up 2 v]);[|apply under;exact PT].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EQ|split;[apply eq_reflexivity|exact tt]]]].
 - eapply ((ArithmeticRawReplacementRenamingNodes.binder_value same) G P T false lam n E X a b x y k F a b v);
   [exact HM|exact HR|exact HA|exact HB|exact RA|exact RS|exact RB|exact BV|exact HK|exact HE|apply eq_reflexivity|apply eq_reflexivity|].
   eapply (ArithmeticFactTransport.transport _ _ _ (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Succ n;F;s;v]);[|exact HT].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition application_result G mode P T n E a b x y k F s v
 (HM:derives G (conditions P)) (HR:derives G (model P T))
 (HA:derives G (at_code P T a)) (HB:derives G (at_code P T b))
 (RA:derives G (replaced P T n E a x))
 (RB:derives G (replaced P T n E b y))
 (BV:derives G (Le (binary (TApp) x y) (worker_bound P))) (HK:derives G (Le k n))
 (HE:derives G (environment mode P k E F))
 (HI:derives G (input mode P k (binary (TApp) a b) s))
 (HT:derives G (replaced P T (Succ n) F s v)) : derives G (shifted P k (binary (TApp) x y) v).
Proof.
 destruct mode.
 - pose proof (push 2 (completion_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
   pose proof (push 2 (completion_bound P) G _ HR) as PR;unfold raise in PR;rewrite model_rename in PR.
   pose proof (push 2 (completion_bound P) G _ HA) as PA;unfold raise in PA;rewrite at_rename in PA.
   pose proof (push 2 (completion_bound P) G _ HB) as PB;unfold raise in PB;rewrite at_rename in PB.
   pose proof (push 2 (completion_bound P) G _ RA) as PRA;unfold raise in PRA;rewrite replaced_rename in PRA.
   pose proof (push 2 (completion_bound P) G _ RB) as PRB;unfold raise in PRB;rewrite replaced_rename in PRB;cbn [rename_term] in PRB.
   pose proof (push 2 (completion_bound P) G _ BV) as PV;unfold raise in PV;cbn [rename_formula] in PV;rewrite binary_rename in PV.
   pose proof (push 2 (completion_bound P) G _ HK) as PK;unfold raise in PK;cbn [rename_formula] in PK.
   pose proof (push 2 (completion_bound P) G _ HE) as PE;unfold raise in PE;rewrite environment_rename in PE.
   pose proof (push 2 (completion_bound P) G _ HT) as PT;unfold raise in PT;rewrite replaced_rename in PT;cbn [rename_term] in PT.
   assert (HV:derives G (ArithmeticShiftNodeView.result (AppNode) (completion_bound P) (completion_table P) (ArithmeticRawReplacementRenamingMode.cut same k) a b s)).
   { eapply ArithmeticShiftNodeView.node_view;[exact (completion_model G P HM)|exact HI]. }
   unfold ArithmeticShiftNodeView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
   unfold raise;rewrite shifted_rename,binary_rename.
   unfold ArithmeticShiftNodeView.point;unfold up;rewrite ArithmeticRawReplacementRenamingMode.cut_rename.
   match goal with |-derives (?A::?C) _=>
   pose proof (and_left _ _ _ (here C A)) as EQ;
   pose proof (and_left _ _ _ (and_right _ _ _ (here C A))) as SA;
   pose proof (and_right _ _ _ (and_right _ _ _ (here C A))) as SB end.
   eapply ((ArithmeticRawReplacementRenamingNodes.application_value same) _ (up_parameters 2 P) (up 2 T) true (up 2 n) (up 2 E) (up 2 a) (up 2 b) (up 2 x) (up 2 y) (up 2 k) (up 2 F) (Var 1) (Var 0) (up 2 v));
   [apply under;exact PM|apply under;exact PR|apply under;exact PA|apply under;exact PB|apply under;exact PRA|apply under;exact PRB|apply under;exact PV|apply under;exact PK|apply under;exact PE|exact SA|unfold ArithmeticRawReplacementRenamingMode.input;rewrite ?ArithmeticRawReplacementRenamingMode.cut_successor;exact SB|].
   eapply (ArithmeticFactTransport.transport _ _ _ (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Succ (up 2 n);up 2 F;up 2 s;up 2 v]);[|apply under;exact PT].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EQ|split;[apply eq_reflexivity|exact tt]]]].
 - eapply ((ArithmeticRawReplacementRenamingNodes.application_value same) G P T false n E a b x y k F a b v);
   [exact HM|exact HR|exact HA|exact HB|exact RA|exact RB|exact BV|exact HK|exact HE|apply eq_reflexivity|apply eq_reflexivity|].
   eapply (ArithmeticFactTransport.transport _ _ _ (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Succ n;F;s;v]);[|exact HT].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]]].
Defined.

End Cutoff.
End ArithmeticRawReplacementRenamingNodeInputs.
