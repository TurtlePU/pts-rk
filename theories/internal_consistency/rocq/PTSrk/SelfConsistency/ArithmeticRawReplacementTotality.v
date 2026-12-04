(** Closed EA construction of simultaneous raw replacement and original output scope. The complete source induction constructs all binder environments and starts from actual ordinary scoped input/environment certificates. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax ArithmeticRawReplacementTotalUse ArithmeticRawReplacementTotalTransport ArithmeticRawReplacementTotalSteps ArithmeticHornCases ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentConstruction ArithmeticIteratedEnvironmentZero.
Module ArithmeticRawReplacementTotality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementTotalSetup.ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax.ArithmeticRawReplacementTotalSyntax ArithmeticRawReplacementTotalUse.ArithmeticRawReplacementTotalUse ArithmeticRawReplacementTotalTransport.ArithmeticRawReplacementTotalTransport ArithmeticRawReplacementTotalSteps.ArithmeticRawReplacementTotalSteps ArithmeticHornCases.ArithmeticHornCases.
Definition point_step G P t n k E d L (HM:derives G (conditions P)) (HP:derives G (before (property P) t))
 (HE:derives G (base_scoped P n k E)) (HT:derives G (source P (Add k d) t))
 (HR:derives G (represented P d E L)) (HL:derives G (lifted_scoped P (Add n d) (Add k d) L)) :
 derives G (certificate P (Add k d) (Add n d) L t).
Proof.
 eapply checker;[|exact (source_model G P HM)|eapply and_left;exact HT|eapply and_right;exact HT].
 change (branches [scope_sort;scope_variable;scope_binder TPi;scope_binder TLam;scope_application] G (source_bound P) (source_table P) (Succ (source_bound P))
 (invoke Scope [Add k d;t]) (certificate P (Add k d) (Add n d) L t)).
 split;[exact (leaf_step G false P n k d L t HM HT HL)|].
 split;[exact (leaf_step G true P n k d L t HM HT HL)|].
 split;[exact (node_step G PiNode P n k E d L t HM HP HE HT HL HR)|].
 split;[exact (node_step G LamNode P n k E d L t HM HP HE HT HL HR)|].
 split;[exact (node_step G AppNode P n k E d L t HM HP HE HT HL HR)|exact tt].
Defined.
Definition at_step G P t (HM:derives G (conditions P)) (HP:derives G (before (property P) t)) : derives G (at_code P t).
Proof.
 pose proof (push 5 (quantifier_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 5 (quantifier_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 4 apply imp_intro.
 eapply point_step;[relax PM|relax PP|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here].
Defined.
Definition all_total G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[relax PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P)) end;apply here.
Defined.
Definition at_offset G P t n k E d L (HM:derives G (conditions P))
 (HE:derives G (base_scoped P n k E)) (HT:derives G (source P (Add k d) t))
 (HR:derives G (represented P d E L)) (HL:derives G (lifted_scoped P (Add n d) (Add k d) L)) :
 derives G (certificate P (Add k d) (Add n d) L t).
Proof. pose proof (all_elim G _ t (all_total G P HM)) as H;rewrite property_inst in H;exact (use_at G P t n k E d L H HE HT HR HL). Defined.
Definition environment_equal G P m n L t E (HQ:derives G (Eq L E)) (H:derives G (certificate P m n L t)) :
 derives G (certificate P m n E t).
Proof.
 pose proof (eq_subst G L E (certificate (rename_parameters Datatypes.S P) (shift_term m) (shift_term n) (Var 0) (shift_term t))) as D.
 unfold inst in D;rewrite !certificate_subst,!parameters_inst,!instantiate_shift_term in D;exact (D HQ H).
Defined.
Definition zero_value G P t n k E L (HM:derives G (conditions P))
 (HE:derives G (base_scoped P n k E)) (HT:derives G (source P k t))
 (HR:derives G (represented P Zero E L)) (HL:derives G (lifted_scoped P (Add n Zero) (Add k Zero) L)) :
 derives G (certificate P k n E t).
Proof.
 eapply environment_equal;[exact (ArithmeticIteratedEnvironmentZero.zero_identity G (environments P) E L (environment_conditions G P HM) HR)|].
 eapply (contexts_equal G P (Add k Zero) (Add n Zero) L t);
 [apply arithmetic,addition_zero|apply arithmetic,addition_zero|].
 eapply at_offset;[exact HM|exact HE| |exact HR|exact HL].
 eapply ArithmeticFactTransport.transport;[|exact HT].
 split;[apply symmetry;apply arithmetic,addition_zero|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition replacement_total G P t n k E (HM:derives G (conditions P))
 (HE:derives G (base_scoped P n k E)) (HT:derives G (source P k t)) : derives G (certificate P k n E t).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HE) as PE;rewrite base_scoped_rename in PE.
 pose proof (renaming _ _ Datatypes.S HT) as PT;rewrite source_rename in PT.
 eapply ex_elim;[exact (ArithmeticIteratedEnvironmentConstruction.construct G (environments P) Zero n k E
 (environment_conditions G P HM) (ArithmeticOrderDeductions.zero _ _) HE)|].
 unfold shift_formula;rewrite certificate_rename.
 eapply zero_value;[relax PM|relax PE|relax PT|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 20
 (let Q:=ArithmeticIteratedEnvironmentSetup.IteratedEnvironmentParameters (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) in
 let P:=RawReplacementTotalParameters Q (Var 2) (Var 1) (Var 0) in
 Imp (conditions P) (All (property P))).
Definition replacement_sentence:=ArithmeticQuantifierBlocks.alls 24
 (let Q:=ArithmeticIteratedEnvironmentSetup.IteratedEnvironmentParameters (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) in
 let P:=RawReplacementTotalParameters Q (Var 6) (Var 5) (Var 4) in
 Imp (conditions P) (Imp (base_scoped P (Var 3) (Var 2) (Var 1)) (Imp (source P (Var 2) (Var 0)) (certificate P (Var 2) (Var 3) (Var 1) (Var 0))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 20 apply all_intro;apply imp_intro;apply all_total;apply here. Defined.
Definition replacement_universal : derives [] replacement_sentence.
Proof. unfold replacement_sentence;do 24 apply all_intro;do 3 apply imp_intro;eapply replacement_total;[apply under,under,here|apply under,here|apply here]. Defined.

End ArithmeticRawReplacementTotality.
