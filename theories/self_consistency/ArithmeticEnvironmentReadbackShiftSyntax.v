(** Bounded source-environment invariant for simultaneous shifting of paired readbacks. Each original entry certificate and its bound is preserved. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticReadbackShiftSetup ArithmeticReadbackShift ArithmeticReadbackScopeSyntax ArithmeticEnvironmentReadbackProgram ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticNormalizedProgram ArithmeticEnvironmentReadbackConstructors ArithmeticStructuralCallBounds ArithmeticEnvironmentReadbackShiftSetup.
Module ArithmeticEnvironmentReadbackShiftSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticEnvironmentReadbackShiftSetup.ArithmeticEnvironmentReadbackShiftSetup.
Definition source_field G P n E F b i (HF:derives G (source_reads P n E F b)) : derives G (Le (nth i [n;E;F;b] Zero) (input_bound P)).
Proof. apply reflects;exact (field_bound G (input_table P) (Succ (input_bound P)) Context [n;E;F;b] i HF). Defined.
Definition map_field G P E F i (HF:derives G (mapped P E F)) : derives G (Le (nth i [E;F] Zero) (map_bound P)).
Proof. apply reflects;exact (field_bound G (map_table P) (Succ (map_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [E;F] i HF). Defined.
Definition point P E n F b X Y:=Imp (source_reads P n E F b) (Imp (mapped P E X) (Imp (mapped P F Y) (output_reads P (Succ n) X Y b))).
Definition at_code P E:=alls 5 (range P) (point (up_parameters 5 P) (up 5 E) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P E n F b X Y : bounded (point P E n F b X Y).
Proof. unfold point;do 3 (apply bounded_imp;[apply fact_bounded|]);apply fact_bounded. Qed.
Lemma at_bounded P E : bounded (at_code P E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P E n F b X Y f : rename_formula f (point P E n F b X Y)=point (rename_parameters f P) (rename_term f E) (rename_term f n) (rename_term f F) (rename_term f b) (rename_term f X) (rename_term f Y).
Proof. unfold point;cbn [rename_formula];rewrite source_reads_rename,!mapped_rename,output_reads_rename;reflexivity. Qed.
Lemma point_subst P E n F b X Y f : subst_formula f (point P E n F b X Y)=point (subst_parameters f P) (subst_term f E) (subst_term f n) (subst_term f F) (subst_term f b) (subst_term f X) (subst_term f Y).
Proof. unfold point;cbn [subst_formula];rewrite source_reads_subst,!mapped_subst,output_reads_subst;reflexivity. Qed.
Lemma at_rename P t f : rename_formula f (at_code P t)=at_code (rename_parameters f P) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P t f : subst_formula f (at_code P t)=at_code (subst_parameters f P) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P t : inst t (property P)=at_code P t.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P t a (HP:derives G (before (property P) t)) (HA:derives G (Le (Succ a) t)) : derives G (at_code P a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;exact H. Defined.

Definition use_at G P E n F b X Y (HP:derives G (at_code P E))
 (HE:derives G (source_reads P n E F b)) (HX:derives G (mapped P E X)) (HY:derives G (mapped P F Y)) : derives G (output_reads P (Succ n) X Y b).
Proof.
 pose (f:=fun z=>match z with 0=>Y|1=>X|2=>b|3=>F|_=>n end).
 assert (HB:forall z,z<5->derives G (Le (f z) (range P))).
 { intros [|[|[|[|[|z]]]]] Hz;try lia;unfold f.
 - eapply transitive;[exact (map_field G P F Y 1 HY)|apply extend_left].
 - eapply transitive;[exact (map_field G P E X 1 HX)|apply extend_left].
 - eapply transitive;[exact (source_field G P n E F b 3 HE)|apply extend_right].
 - eapply transitive;[exact (source_field G P n E F b 2 HE)|apply extend_right].
 - eapply transitive;[exact (source_field G P n E F b 0 HE)|apply extend_right]. }
 pose proof (assigned 5 G (range P) _ f HB HP) as H;rewrite point_subst,parameters_assign,assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HE) HX) HY).
Defined.
Definition head_bound G P n E F b X Y (HE:derives G (source_reads P n E F b)) (HX:derives G (mapped P E X)) (HY:derives G (mapped P F Y)) :
 derives G (Le (ArithmeticEnvironmentReadbackProgram.query (Succ n) X Y b) (output_bound P)).
Proof.
 apply pair_monotone;[apply reflexive|apply pair_monotone;[|apply pair_monotone;[|apply pair_monotone;[|apply pair_monotone;[|apply reflexive]]]]].
 - apply successor_monotone;eapply transitive;[exact (source_field G P n E F b 0 HE)|eapply transitive;apply extend_right].
 - eapply transitive;[exact (map_field G P E X 1 HX)|eapply transitive;[apply extend_left|apply successor_right,extend_right]].
 - eapply transitive;[exact (map_field G P F Y 1 HY)|eapply transitive;[apply extend_left|apply successor_right,extend_right]].
 - eapply transitive;[exact (source_field G P n E F b 3 HE)|eapply transitive;[apply extend_right|apply successor_right,extend_right]].
Defined.
Definition readback_shift G P n t c v x y (HM:derives G (conditions P))
 (HR:derives G (source_read P n t c v)) (HX:derives G (shifted P t x)) (HY:derives G (shifted P v y)) : derives G (output_read P (Succ n) x c y).
Proof. exact (ArithmeticReadbackShift.readback_transport G ArithmeticReadbackScopeSyntax.NormalRead (shift_setup P) n Zero t c v x y (shift_conditions G P HM) (ArithmeticOrderDeductions.zero G n) HR HX HY). Defined.

End ArithmeticEnvironmentReadbackShiftSyntax.
