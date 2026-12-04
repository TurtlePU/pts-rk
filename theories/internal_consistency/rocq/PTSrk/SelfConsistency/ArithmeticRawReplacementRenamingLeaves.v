(** Raw replacement renaming for both leaf constructors. The mapped and aligned environment laws are reused through actual shared lookup agreement. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ArithmeticRawReplacementRenamingMode StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementProgram ArithmeticRawReplacementFunctionLeaves ArithmeticHereditaryFacts ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalityMode ArithmeticHereditaryNaturalityOperations ArithmeticHereditaryNaturalitySorts ArithmeticRawReplacementRenamingSyntax ArithmeticRawReplacementRenamingBase ArithmeticOperationLeaves ArithmeticMappedLookupAgreement ArithmeticAlignedLookupAgreement ArithmeticShiftIndexView ArithmeticShiftIndexViewSyntax.
Module ArithmeticRawReplacementRenamingLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalityMode.ArithmeticHereditaryNaturalityMode ArithmeticRawReplacementRenamingSyntax.ArithmeticRawReplacementRenamingSyntax ArithmeticRawReplacementRenamingBase.ArithmeticRawReplacementRenamingBase.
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
Local Abbreviation environment_lift := (ArithmeticRawReplacementRenamingBase.environment_lift same).

Definition sort_value G mode P T n a k F s v (HM:derives G (conditions P)) (HR:derives G (model P T))
 (HK:derives G (Le k n)) (BA:derives G (Le (unary TSort a) (worker_bound P)))
 (HS:derives G (ArithmeticCheckerFacts.fact (syntax_table P) (Succ (syntax_bound P)) Scope [n;unary TSort a]))
 (HI:derives G (input mode P k (unary TSort a) s))
 (HT:derives G (replaced P T (Succ n) F s v)) : derives G (shifted P k (unary TSort a) v).
Proof.
 assert (ES:derives G (Eq s (unary TSort a))).
 { destruct mode.
 - exact (ArithmeticOperationLeaves.shift_sort_value G (completion_bound P) (completion_table P) (Succ (completion_bound P)) (ArithmeticRawReplacementRenamingMode.cut same k) a s (completion_model G P HM) HI).
 - apply symmetry;exact HI. }
 assert (HO:derives G (replaced P T (Succ n) F (unary TSort a) v)).
 { eapply (ArithmeticFactTransport.transport _ _ _ (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Succ n;F;s;v]);[|exact HT].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact ES|split;[apply eq_reflexivity|exact tt]]]]. }
 pose proof (ArithmeticRawReplacementFunctionLeaves.sort_value G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) T (Succ n) F a v HR HO) as EV.
 eapply (ArithmeticFactTransport.transport _ _ _ Shift [k;unary TSort a;unary TSort a]);[|eapply ArithmeticHereditaryNaturalitySorts.sort_shift;[exact HM| |exact BA|exact HS]].
 - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EV|exact tt]]].
 - apply forget_successor;exact (cutoff G P T n F s v k HK HT).
Defined.
Definition mapped_variable G P T n E F a i u k v (HM:derives G (conditions P)) (HR:derives G (model P T))
 (HN:derives G (ArithmeticCheckerFacts.fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
 (HG:derives G (raw P T ArithmeticRawReplacementProgram.Get [E;i;u]))
 (HE:derives G (mapped P k E F))
 (HT:derives G (replaced P T (Succ n) F (unary TVar a) v)) : derives G (shifted P k u v).
Proof.
 pose proof (variable_lookup G P T (Succ n) F a i v HM HR (ArithmeticHereditaryNaturalityOperations.export G P Natural [a;i] HM HN) HT) as HV.
 exact (ArithmeticMappedLookupAgreement.lookup_naturality G (base P) (lookup_bound P) (lookup_table P) k E F i u v
 (map_conditions G P HM) (lookup_model G P HM) (lookup_capacity G P HM) HE (get_fact G P T E i u HM HR HG) HV).
Defined.
Definition aligned_variable G P T n E F a i u k s v (HM:derives G (conditions P)) (HR:derives G (model P T))
 (HN:derives G (ArithmeticCheckerFacts.fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
 (HG:derives G (raw P T ArithmeticRawReplacementProgram.Get [E;i;u]))
 (HK:derives G (Le k n)) (HE:derives G (aligned P (ArithmeticRawReplacementRenamingMode.cut same k) k E F))
 (HS:derives G (shifted P (ArithmeticRawReplacementRenamingMode.cut same k) (unary TVar a) s))
 (HT:derives G (replaced P T (Succ n) F s v)) : derives G (shifted P k u v).
Proof.
 pose proof (cutoff G P T n F s v k HK HT) as BK.
 pose proof (get_fact G P T E i u HM HR HG) as OG.
 pose proof (ArithmeticHereditaryNaturalityOperations.export G P Natural [a;i] HM HN) as HN0.
 pose proof (push 2 (completion_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (completion_bound P) G _ HR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 2 (completion_bound P) G _ OG) as PG;unfold raise in PG;rewrite ArithmeticHereditaryFacts.fact_rename in PG;cbn [List.map] in PG.
 pose proof (push 2 (completion_bound P) G _ HE) as PE;unfold raise in PE;rewrite aligned_rename,ArithmeticRawReplacementRenamingMode.cut_rename in PE;cbn [rename_term] in PE.
 pose proof (push 2 (completion_bound P) G _ BK) as PB;unfold raise in PB;cbn [rename_formula rename_term] in PB.
 pose proof (push 2 (completion_bound P) G _ HT) as PT;unfold raise in PT;rewrite replaced_rename in PT;cbn [rename_term] in PT.
 pose proof (ArithmeticShiftIndexView.variable_view G (completion_bound P) (completion_table P) (ArithmeticRawReplacementRenamingMode.cut same k) a i s (completion_model G P HM) HN0 HS) as HV.
 unfold ArithmeticShiftIndexViewSyntax.result,up in HV;rewrite ArithmeticRawReplacementRenamingMode.cut_rename in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite shifted_rename.
 eapply (ArithmeticAlignedLookupAgreement.lookup_naturality _ (base (up_parameters 2 P)) (up 2 (lookup_bound P)) (up 2 (lookup_table P))
 (up 2 k) (ArithmeticRawReplacementRenamingMode.cut same (up 2 k)) (up 2 E) (up 2 F) (up 2 i) (Var 0) (up 2 u) (up 2 v)).
 - eapply alignment_conditions;apply under;exact PM.
 - eapply lookup_model;apply under;exact PM.
 - eapply lookup_capacity;apply under;exact PM.
 - destruct same;[apply forget_successor|];apply under;exact PB.
 - apply under;exact PE.
 - apply under;exact PG.
 - eapply (variable_lookup _ (up_parameters 2 P) (up 2 T) (Succ (up 2 n)) (up 2 F) (Var 1) (Var 0) (up 2 v));
   [apply under;exact PM|apply under;exact PR| |].
   + eapply and_left;eapply and_right;apply here.
   + eapply (ArithmeticFactTransport.transport _ _ _ (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace)
     [Succ (up 2 n);up 2 F;up 2 s;up 2 v]);[|apply under;exact PT].
     split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply and_left;apply here|split;[apply eq_reflexivity|exact tt]]]].
 - eapply and_right;eapply and_right;apply here.
Defined.
Definition variable_value G mode P T n E F a i u k s v (HM:derives G (conditions P)) (HR:derives G (model P T))
 (HN:derives G (ArithmeticCheckerFacts.fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
 (HG:derives G (raw P T ArithmeticRawReplacementProgram.Get [E;i;u]))
 (HK:derives G (Le k n)) (HE:derives G (environment mode P k E F))
 (HS:derives G (input mode P k (unary TVar a) s))
 (HT:derives G (replaced P T (Succ n) F s v)) : derives G (shifted P k u v).
Proof.
 destruct mode.
 - exact (aligned_variable G P T n E F a i u k s v HM HR HN HG HK HE HS HT).
 - eapply mapped_variable;[exact HM|exact HR|exact HN|exact HG|exact HE|].
   eapply (ArithmeticFactTransport.transport _ _ _ (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Succ n;F;s;v]);[|exact HT].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HS|split;[apply eq_reflexivity|exact tt]]]].
Defined.

End Cutoff.
End ArithmeticRawReplacementRenamingLeaves.
