(** Bounded source-environment invariant for simultaneous shifting of paired readbacks. Each original entry certificate and its bound is preserved. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticReadbackShiftSetup ArithmeticReadbackShift ArithmeticReadbackScopeSyntax ArithmeticEnvironmentReadbackProgram ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticNormalizedProgram ArithmeticEnvironmentReadbackConstructors ArithmeticStructuralCallBounds ArithmeticFixedEnvironmentReadbackSetup.
From PTSrk.SelfConsistency Require Import ArithmeticUniformReadbackShift.
Module ArithmeticFixedEnvironmentReadbackSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticFixedEnvironmentReadbackSetup.ArithmeticFixedEnvironmentReadbackSetup.
Definition source_field G P n E F b i (HF:derives G (source_reads P n E F b)) : derives G (Le (nth i [n;E;F;b] Zero) (input_bound P)).
Proof. apply reflects;exact (field_bound G (input_table P) (Succ (input_bound P)) Context [n;E;F;b] i HF). Defined.
Definition map_field G P E F i (HF:derives G (mapped P E F)) : derives G (Le (nth i [E;F] Zero) (map_bound P)).
Proof. apply reflects;exact (field_bound G (map_table P) (Succ (map_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [E;F] i HF). Defined.
Definition post P n b X Y:=And (Le (Succ n) (endpoint_bound P))
 (And (Le X (endpoint_bound P)) (And (Le Y (endpoint_bound P)) (Le b (certificate_bound P)))).
Lemma post_rename P n b X Y f : rename_formula f (post P n b X Y)=post (rename_parameters f P)
 (rename_term f n) (rename_term f b) (rename_term f X) (rename_term f Y).
Proof. reflexivity. Qed.
Lemma post_subst P n b X Y f : subst_formula f (post P n b X Y)=post (subst_parameters f P)
 (subst_term f n) (subst_term f b) (subst_term f X) (subst_term f Y).
Proof. reflexivity. Qed.
Definition post_context G P n b X Y (HO:derives G (post P n b X Y)) : derives G (Le (Succ n) (endpoint_bound P)).
Proof. exact (and_left _ _ _ HO). Defined.
Definition post_left G P n b X Y (HO:derives G (post P n b X Y)) : derives G (Le X (endpoint_bound P)).
Proof. exact (and_left _ _ _ (and_right _ _ _ HO)). Defined.
Definition post_right G P n b X Y (HO:derives G (post P n b X Y)) : derives G (Le Y (endpoint_bound P)).
Proof. exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HO))). Defined.
Definition post_certificate G P n b X Y (HO:derives G (post P n b X Y)) : derives G (Le b (certificate_bound P)).
Proof. exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HO))). Defined.
Definition post_tails G P n b VX Y EX x FY y (HO:derives G (post P n b VX Y))
 (EQX:derives G (Eq VX (binary GExtend EX x))) (EQY:derives G (Eq Y (binary GExtend FY y))) :
 derives G (post P n b EX FY).
Proof.
 apply and_intro;[exact (post_context G P n b VX Y HO)|apply and_intro].
 - eapply transitive;[apply forget_successor,first_bound|eapply left_equality;[exact EQX|exact (post_left G P n b VX Y HO)]].
 - apply and_intro;[|exact (post_certificate G P n b VX Y HO)].
   eapply transitive;[apply forget_successor,first_bound|eapply left_equality;[exact EQY|exact (post_right G P n b VX Y HO)]].
Defined.
Definition post_entries G P n b c VX Y EX x FY y (HO:derives G (post P n b VX Y))
 (HC:derives G (Le c b)) (EQX:derives G (Eq VX (binary GExtend EX x))) (EQY:derives G (Eq Y (binary GExtend FY y))) :
 derives G (post P n c x y).
Proof.
 apply and_intro;[exact (post_context G P n b VX Y HO)|apply and_intro].
 - eapply transitive;[apply forget_successor,second_bound|eapply left_equality;[exact EQX|exact (post_left G P n b VX Y HO)]].
 - apply and_intro.
   + eapply transitive;[apply forget_successor,second_bound|eapply left_equality;[exact EQY|exact (post_right G P n b VX Y HO)]].
   + eapply transitive;[exact HC|exact (post_certificate G P n b VX Y HO)].
Defined.
Definition point P E n F b X Y:=Imp (source_reads P n E F b) (Imp (mapped P E X) (Imp (mapped P F Y) (Imp (post P n b X Y) (output_reads P (Succ n) X Y b)))).
Definition at_code P E:=alls 5 (range P) (point (up_parameters 5 P) (up 5 E) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P E n F b X Y : bounded (point P E n F b X Y).
Proof. unfold point;do 3 (apply bounded_imp;[apply fact_bounded|]);apply bounded_imp;[repeat constructor|apply fact_bounded]. Qed.
Lemma at_bounded P E : bounded (at_code P E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P E n F b X Y f : rename_formula f (point P E n F b X Y)=point (rename_parameters f P) (rename_term f E) (rename_term f n) (rename_term f F) (rename_term f b) (rename_term f X) (rename_term f Y).
Proof. unfold point;cbn [rename_formula];rewrite source_reads_rename,!mapped_rename,post_rename,output_reads_rename;reflexivity. Qed.
Lemma point_subst P E n F b X Y f : subst_formula f (point P E n F b X Y)=point (subst_parameters f P) (subst_term f E) (subst_term f n) (subst_term f F) (subst_term f b) (subst_term f X) (subst_term f Y).
Proof. unfold point;cbn [subst_formula];rewrite source_reads_subst,!mapped_subst,post_subst,output_reads_subst;reflexivity. Qed.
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
 (HE:derives G (source_reads P n E F b)) (HX:derives G (mapped P E X)) (HY:derives G (mapped P F Y)) (HO:derives G (post P n b X Y)) : derives G (output_reads P (Succ n) X Y b).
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
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HE) HX) HY) HO).
Defined.
Definition head_bound G P n b X Y (HM:derives G (conditions P)) (HO:derives G (post P n b X Y)) :
 derives G (Le (ArithmeticEnvironmentReadbackProgram.query (Succ n) X Y b) (output_bound P)).
Proof.
 eapply transitive;[|exact (output_capacity G P HM)].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[exact (post_context G P n b X Y HO)|]].
 apply pair_monotone;[exact (post_left G P n b X Y HO)|].
 apply pair_monotone;[exact (post_right G P n b X Y HO)|].
 apply pair_monotone;[exact (post_certificate G P n b X Y HO)|apply reflexive].
Defined.
Definition readback_shift G P n t c v x y (HM:derives G (conditions P))
 (HR:derives G (source_read P n t c v)) (HX:derives G (shifted P t x)) (HY:derives G (shifted P v y))
 (HO:derives G (post P n c x y)) : derives G (output_read P (Succ n) x c y).
Proof. exact (ArithmeticUniformReadbackShift.transport G (base_bound P) (base_table P) (read_bound P) (read_table P)
 (endpoint_bound P) (certificate_bound P) (target_bound P) (target_original P) (output_aux_bound P) (output_aux P)
 true n Zero t c v x y (original_model G P HM) (read_model G P HM) (target_original_model G P HM)
 (target_read_model G P HM) (original_capacity G P HM) (normal_capacity G P HM) HR HX HY (ArithmeticOrderDeductions.zero G n)
 (post_context G P n c x y HO) (post_left G P n c x y HO) (post_certificate G P n c x y HO) (post_right G P n c x y HO)). Defined.
End ArithmeticFixedEnvironmentReadbackSyntax.
Print Assumptions ArithmeticFixedEnvironmentReadbackSyntax.readback_shift.
