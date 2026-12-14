(** A bounded mapped environment with its envelope and original scope certificate. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticEnvironmentShiftBounds ArithmeticOffsetEnvironmentProgram ArithmeticOffsetEnvironmentBounds ArithmeticOffsetEnvironmentSetup.
Module ArithmeticOffsetEnvironmentSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentShiftBounds.ArithmeticEnvironmentShiftBounds.
Import ArithmeticOffsetEnvironmentSetup.ArithmeticOffsetEnvironmentSetup.
Definition exponent P E:=ArithmeticOffsetEnvironmentBounds.exponent (base_bound P) (source_bound P) E.
Lemma exponent_rename P E f : rename_term f (exponent P E)=exponent (rename_parameters f P) (rename_term f E).
Proof. unfold exponent;rewrite ArithmeticOffsetEnvironmentBounds.exponent_rename;reflexivity. Qed.
Lemma exponent_subst P E f : subst_term f (exponent P E)=exponent (subst_parameters f P) (subst_term f E).
Proof. unfold exponent;rewrite ArithmeticOffsetEnvironmentBounds.exponent_subst;reflexivity. Qed.
Definition mapped P d E F:=ArithmeticOffsetEnvironmentProgram.fact (map_table P) (Succ (map_bound P)) d E F.
Definition scoped P n k F:=fact (target_table P) (Succ (target_bound P)) (slot EnvScope) [n;k;F].
Definition source_scoped P n k E:=fact (source_table P) (Succ (source_bound P)) (slot EnvScope) [n;k;E].
Lemma mapped_rename P d E F f : rename_formula f (mapped P d E F)=mapped (rename_parameters f P) (rename_term f d) (rename_term f E) (rename_term f F).
Proof. unfold mapped;rewrite ArithmeticOffsetEnvironmentProgram.fact_rename;reflexivity. Qed.
Lemma mapped_subst P d E F f : subst_formula f (mapped P d E F)=mapped (subst_parameters f P) (subst_term f d) (subst_term f E) (subst_term f F).
Proof. unfold mapped;rewrite ArithmeticOffsetEnvironmentProgram.fact_subst;reflexivity. Qed.
Lemma scoped_rename P n k F f : rename_formula f (scoped P n k F)=scoped (rename_parameters f P) (rename_term f n) (rename_term f k) (rename_term f F).
Proof. unfold scoped;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma scoped_subst P n k F f : subst_formula f (scoped P n k F)=scoped (subst_parameters f P) (subst_term f n) (subst_term f k) (subst_term f F).
Proof. unfold scoped;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma source_scoped_rename P n k E f : rename_formula f (source_scoped P n k E)=source_scoped (rename_parameters f P) (rename_term f n) (rename_term f k) (rename_term f E).
Proof. unfold source_scoped;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma source_scoped_subst P n k E f : subst_formula f (source_scoped P n k E)=source_scoped (subst_parameters f P) (subst_term f n) (subst_term f k) (subst_term f E).
Proof. unfold source_scoped;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Definition certificate P d n k E:=BEx (Exp (exponent P E))
 (And (envelope (exponent (rename_parameters Datatypes.S P) (shift_term E)) (Var 0))
 (And (mapped (rename_parameters Datatypes.S P) (shift_term d) (shift_term E) (Var 0))
 (scoped (rename_parameters Datatypes.S P) (Add (shift_term n) (shift_term d)) (shift_term k) (Var 0)))).
Definition point P d n k E:=Imp (source_scoped P n k E) (certificate P d n k E).
Definition at_code P d E:=alls 2 (source_bound P)
 (point (up_parameters 2 P) (up 2 d) (Var 1) (Var 0) (up 2 E)).
Definition property P d:=at_code (rename_parameters Datatypes.S P) (shift_term d) (Var 0).
Lemma certificate_bounded P d n k E : bounded (certificate P d n k E).
Proof. apply bounded_ex,bounded_and;[constructor|apply bounded_and;apply fact_bounded]. Qed.
Lemma certificate_rename P d n k E f : rename_formula f (certificate P d n k E)=
 certificate (rename_parameters f P) (rename_term f d) (rename_term f n) (rename_term f k) (rename_term f E).
Proof.
 unfold certificate,BEx;cbn [rename_formula rename_term];rewrite ?exponent_rename,?envelope_rename,?mapped_rename,?scoped_rename,?rename_shift;
 cbn [map rename_term lift_rename];rewrite ?exponent_rename,?rename_shift,?parameters_shift;reflexivity.
Qed.
Lemma parameters_lift P f : subst_parameters (lift_subst f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (subst_parameters f P).
Proof. unfold rename_parameters,subst_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply lift_shift. Qed.
Lemma certificate_subst P d n k E f : subst_formula f (certificate P d n k E)=
 certificate (subst_parameters f P) (subst_term f d) (subst_term f n) (subst_term f k) (subst_term f E).
Proof.
 unfold certificate,BEx;cbn [subst_formula subst_term];rewrite ?exponent_subst,?ArithmeticNaturalTotality.envelope_subst,?mapped_subst,?scoped_subst,?lift_shift;
 cbn [map subst_term lift_subst];rewrite ?exponent_subst,?lift_shift,?parameters_lift;reflexivity.
Qed.
Definition introduce G P d n k E F (HE:derives G (envelope (exponent P E) F))
 (HM:derives G (mapped P d E F)) (HS:derives G (scoped P (Add n d) k F)) : derives G (certificate P d n k E).
Proof.
 apply (ex_intro _ _ F);cbn [inst subst_formula subst_term replace_zero].
 rewrite ArithmeticNaturalTotality.envelope_subst,mapped_subst,scoped_subst;cbn [map subst_term replace_zero];
 rewrite exponent_subst,!instantiate_shift_term,!parameters_inst.
 apply and_intro;[eapply transitive;[apply extend_right|exact HE]|].
 apply and_intro;[exact HE|apply and_intro;assumption].
Defined.
Lemma point_bounded P d n k E : bounded (point P d n k E).
Proof. apply bounded_imp;[apply fact_bounded|apply certificate_bounded]. Qed.
Lemma point_rename P d n k E f : rename_formula f (point P d n k E)=point (rename_parameters f P) (rename_term f d) (rename_term f n) (rename_term f k) (rename_term f E).
Proof. unfold point;cbn [rename_formula];rewrite source_scoped_rename,certificate_rename;reflexivity. Qed.
Lemma point_subst P d n k E f : subst_formula f (point P d n k E)=point (subst_parameters f P) (subst_term f d) (subst_term f n) (subst_term f k) (subst_term f E).
Proof. unfold point;cbn [subst_formula];rewrite source_scoped_subst,certificate_subst;reflexivity. Qed.
Lemma at_bounded P d E : bounded (at_code P d E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma at_rename P d E f : rename_formula f (at_code P d E)=at_code (rename_parameters f P) (rename_term f d) (rename_term f E).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename,up_parameters_rename;
 cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P d E f : subst_formula f (at_code P d E)=at_code (subst_parameters f P) (subst_term f d) (subst_term f E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up,up_parameters_subst;
 cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P d E : inst E (property P d)=at_code P d E.
Proof. unfold property,inst;rewrite at_subst,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename P d f : rename_formula (lift_rename f) (property P d)=property (rename_parameters f P) (rename_term f d).
Proof. unfold property;rewrite at_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma past_property P d : past (property P d)=before (property (rename_parameters Datatypes.S P) (shift_term d)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G P d E n k (HU:derives G (at_code P d E)) (HF:derives G (source_scoped P n k E)) : derives G (certificate P d n k E).
Proof.
 pose (s:=fun z=>match z with 0=>k|_=>n end).
 assert (HB:forall z,z<2->derives G (Le (s z) (source_bound P))).
 { intros [|[|z]] Hz;try lia;unfold s.
   - exact (reflects G _ _ (field_bound G (source_table P) (Succ (source_bound P)) (slot EnvScope) [n;k;E] 1 HF)).
   - exact (reflects G _ _ (field_bound G (source_table P) (Succ (source_bound P)) (slot EnvScope) [n;k;E] 0 HF)). }
 pose proof (assigned 2 G (source_bound P) _ s HB HU) as H;rewrite point_subst,parameters_assign,!assign_up in H.
 exact (imp_elim _ _ _ H HF).
Defined.
Definition prior_value G P d E a (HP:derives G (before (property P d) E)) (HA:derives G (Le (Succ a) E)) : derives G (at_code P d a).
Proof. pose proof (use_row G _ E a HP HA) as H;rewrite property_inst in H;exact H. Defined.
Definition length_equal G P d n k E q (HE:derives G (Eq n q)) (H:derives G (certificate P d n k E)) : derives G (certificate P d q k E).
Proof.
 pose proof (eq_subst G n q (certificate (rename_parameters Datatypes.S P) (shift_term d) (Var 0) (shift_term k) (shift_term E))) as D.
 unfold inst in D;rewrite !certificate_subst in D;cbn [subst_term replace_zero] in D;rewrite !parameters_inst,!instantiate_shift_term in D.
 exact (D HE H).
Defined.
Definition arity_equal G P d n k E q (HE:derives G (Eq k q)) (H:derives G (certificate P d n k E)) : derives G (certificate P d n q E).
Proof.
 pose proof (eq_subst G k q (certificate (rename_parameters Datatypes.S P) (shift_term d) (shift_term n) (Var 0) (shift_term E))) as D.
 unfold inst in D;rewrite !certificate_subst in D;cbn [subst_term replace_zero] in D;rewrite !parameters_inst,!instantiate_shift_term in D.
 exact (D HE H).
Defined.
Definition input_equal G P d n k E q (HE:derives G (Eq E q)) (H:derives G (certificate P d n k E)) : derives G (certificate P d n k q).
Proof.
 pose proof (eq_subst G E q (certificate (rename_parameters Datatypes.S P) (shift_term d) (shift_term n) (shift_term k) (Var 0))) as D.
 unfold inst in D;rewrite !certificate_subst in D;cbn [subst_term replace_zero] in D;rewrite !parameters_inst,!instantiate_shift_term in D.
 exact (D HE H).
Defined.
End ArithmeticOffsetEnvironmentSyntax.
Print Assumptions ArithmeticOffsetEnvironmentSyntax.introduce.
Print Assumptions ArithmeticOffsetEnvironmentSyntax.use_at.
