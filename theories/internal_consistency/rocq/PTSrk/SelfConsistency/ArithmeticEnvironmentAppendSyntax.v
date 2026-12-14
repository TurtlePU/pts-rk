(** Bounded append output with its source-dependent envelope and original scope of the summed length. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticEnvironmentShiftBounds ArithmeticOffsetEnvironmentProgram ArithmeticOffsetEnvironmentBounds ArithmeticOffsetEnvironmentSetup ArithmeticEnvironmentAppendSetup.
Module ArithmeticEnvironmentAppendSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentShiftBounds.ArithmeticEnvironmentShiftBounds.
Import ArithmeticEnvironmentAppendSetup.ArithmeticEnvironmentAppendSetup.
Definition appended P E I F:=ArithmeticOffsetEnvironmentProgram.appended (append_table P) (Succ (append_bound P)) E I F.
Definition scoped P n k F:=fact (target_table P) (Succ (target_bound P)) (slot EnvScope) [n;k;F].
Definition source_scoped P n k E:=fact (source_table P) (Succ (source_bound P)) (slot EnvScope) [n;k;E].
Lemma appended_rename P E I F f : rename_formula f (appended P E I F)=appended (rename_parameters f P) (rename_term f E) (rename_term f I) (rename_term f F).
Proof. unfold appended;rewrite ArithmeticOffsetEnvironmentProgram.appended_rename;reflexivity. Qed.
Lemma appended_subst P E I F f : subst_formula f (appended P E I F)=appended (subst_parameters f P) (subst_term f E) (subst_term f I) (subst_term f F).
Proof. unfold appended;rewrite ArithmeticOffsetEnvironmentProgram.appended_subst;reflexivity. Qed.
Lemma scoped_rename P n k F f : rename_formula f (scoped P n k F)=scoped (rename_parameters f P) (rename_term f n) (rename_term f k) (rename_term f F).
Proof. unfold scoped;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma scoped_subst P n k F f : subst_formula f (scoped P n k F)=scoped (subst_parameters f P) (subst_term f n) (subst_term f k) (subst_term f F).
Proof. unfold scoped;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma source_scoped_rename P n k E f : rename_formula f (source_scoped P n k E)=source_scoped (rename_parameters f P) (rename_term f n) (rename_term f k) (rename_term f E).
Proof. unfold source_scoped;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma source_scoped_subst P n k E f : subst_formula f (source_scoped P n k E)=source_scoped (subst_parameters f P) (subst_term f n) (subst_term f k) (subst_term f E).
Proof. unfold source_scoped;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Definition output P l E n k I F:=And (envelope (exponent (source_bound P) I) F) (And (appended P E I F) (scoped P n (Add l k) F)).
Lemma output_bounded P l E n k I F : bounded (output P l E n k I F).
Proof. apply bounded_and;[constructor|apply bounded_and;apply fact_bounded]. Qed.
Lemma output_rename P l E n k I F f : rename_formula f (output P l E n k I F)=output (rename_parameters f P) (rename_term f l) (rename_term f E) (rename_term f n) (rename_term f k) (rename_term f I) (rename_term f F).
Proof. unfold output;cbn [rename_formula];rewrite envelope_rename,exponent_rename,appended_rename,scoped_rename;reflexivity. Qed.
Lemma output_subst P l E n k I F f : subst_formula f (output P l E n k I F)=output (subst_parameters f P) (subst_term f l) (subst_term f E) (subst_term f n) (subst_term f k) (subst_term f I) (subst_term f F).
Proof. unfold output;cbn [subst_formula];rewrite ArithmeticNaturalTotality.envelope_subst,exponent_subst,appended_subst,scoped_subst;reflexivity. Qed.
Definition certificate P l E n k I:=BEx (Exp (exponent (source_bound P) I))
 (output (rename_parameters Datatypes.S P) (shift_term l) (shift_term E) (shift_term n) (shift_term k) (shift_term I) (Var 0)).
Lemma parameters_lift P f : subst_parameters (lift_subst f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (subst_parameters f P).
Proof. unfold rename_parameters,subst_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply lift_shift. Qed.
Lemma certificate_bounded P l E n k I : bounded (certificate P l E n k I).
Proof. apply bounded_ex,output_bounded. Qed.
Lemma certificate_rename P l E n k I f : rename_formula f (certificate P l E n k I)=certificate (rename_parameters f P) (rename_term f l) (rename_term f E) (rename_term f n) (rename_term f k) (rename_term f I).
Proof. unfold certificate,BEx;cbn [rename_formula rename_term];rewrite ?exponent_rename,output_rename,?rename_shift,parameters_shift;cbn [rename_term lift_rename];rewrite ?exponent_rename,?rename_shift;reflexivity. Qed.
Lemma certificate_subst P l E n k I f : subst_formula f (certificate P l E n k I)=certificate (subst_parameters f P) (subst_term f l) (subst_term f E) (subst_term f n) (subst_term f k) (subst_term f I).
Proof. unfold certificate,BEx;cbn [subst_formula subst_term];rewrite ?exponent_subst,output_subst,?lift_shift,parameters_lift;cbn [subst_term lift_subst];rewrite ?exponent_subst,?lift_shift;reflexivity. Qed.
Definition introduce G P l E n k I F (HB:derives G (envelope (exponent (source_bound P) I) F))
 (HA:derives G (appended P E I F)) (HS:derives G (scoped P n (Add l k) F)) : derives G (certificate P l E n k I).
Proof.
 apply (ex_intro _ _ F);cbn [inst subst_formula subst_term replace_zero].
 rewrite ?exponent_subst,output_subst,parameters_inst,!instantiate_shift_term.
 apply and_intro;[eapply transitive;[apply extend_right|exact HB]|].
 apply and_intro;[exact HB|apply and_intro;assumption].
Defined.
Definition point P l E n k I:=Imp (source_scoped P n l E) (Imp (source_scoped P n k I) (certificate P l E n k I)).
Definition at_code P l E I:=alls 2 (source_bound P) (point (up_parameters 2 P) (up 2 l) (up 2 E) (Var 1) (Var 0) (up 2 I)).
Definition property P l E:=at_code (rename_parameters Datatypes.S P) (shift_term l) (shift_term E) (Var 0).
Lemma point_bounded P l E n k I : bounded (point P l E n k I).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|apply certificate_bounded]]. Qed.
Lemma point_rename P l E n k I f : rename_formula f (point P l E n k I)=point (rename_parameters f P) (rename_term f l) (rename_term f E) (rename_term f n) (rename_term f k) (rename_term f I).
Proof. unfold point;cbn [rename_formula];rewrite !source_scoped_rename,certificate_rename;reflexivity. Qed.
Lemma point_subst P l E n k I f : subst_formula f (point P l E n k I)=point (subst_parameters f P) (subst_term f l) (subst_term f E) (subst_term f n) (subst_term f k) (subst_term f I).
Proof. unfold point;cbn [subst_formula];rewrite !source_scoped_subst,certificate_subst;reflexivity. Qed.
Lemma at_bounded P l E I : bounded (at_code P l E I).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma at_rename P l E I f : rename_formula f (at_code P l E I)=at_code (rename_parameters f P) (rename_term f l) (rename_term f E) (rename_term f I).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename,up_parameters_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P l E I f : subst_formula f (at_code P l E I)=at_code (subst_parameters f P) (subst_term f l) (subst_term f E) (subst_term f I).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up,up_parameters_subst;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P l E I : inst I (property P l E)=at_code P l E I.
Proof. unfold property,inst;rewrite at_subst,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename P l E f : rename_formula (lift_rename f) (property P l E)=property (rename_parameters f P) (rename_term f l) (rename_term f E).
Proof. unfold property;rewrite at_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma past_property P l E : past (property P l E)=before (property (rename_parameters Datatypes.S P) (shift_term l) (shift_term E)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G P l E I n k (HU:derives G (at_code P l E I)) (HE:derives G (source_scoped P n l E)) (HI:derives G (source_scoped P n k I)) : derives G (certificate P l E n k I).
Proof.
 pose (s:=fun z=>match z with 0=>k|_=>n end).
 assert (HB:forall z,z<2->derives G (Le (s z) (source_bound P))).
 { intros [|[|z]] Hz;try lia;unfold s.
   - exact (reflects G _ _ (field_bound G (source_table P) (Succ (source_bound P)) (slot EnvScope) [n;k;I] 1 HI)).
   - exact (reflects G _ _ (field_bound G (source_table P) (Succ (source_bound P)) (slot EnvScope) [n;k;I] 0 HI)). }
 pose proof (assigned 2 G (source_bound P) _ s HB HU) as H;rewrite point_subst,parameters_assign,!assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ H HE) HI).
Defined.
Definition prior_value G P l E I a (HP:derives G (before (property P l E) I)) (HA:derives G (Le (Succ a) I)) : derives G (at_code P l E a).
Proof. pose proof (use_row G _ I a HP HA) as H;rewrite property_inst in H;exact H. Defined.
Definition length_equal G P l E n k I q (HE:derives G (Eq n q)) (H:derives G (certificate P l E n k I)) : derives G (certificate P l E q k I).
Proof.
 pose proof (eq_subst G n q (certificate (rename_parameters Datatypes.S P) (shift_term l) (shift_term E) (Var 0) (shift_term k) (shift_term I))) as D.
 unfold inst in D;rewrite !certificate_subst in D;cbn [subst_term replace_zero] in D;rewrite !parameters_inst,!instantiate_shift_term in D.
 exact (D HE H).
Defined.
Definition arity_equal G P l E n k I q (HE:derives G (Eq k q)) (H:derives G (certificate P l E n k I)) : derives G (certificate P l E n q I).
Proof.
 pose proof (eq_subst G k q (certificate (rename_parameters Datatypes.S P) (shift_term l) (shift_term E) (shift_term n) (Var 0) (shift_term I))) as D.
 unfold inst in D;rewrite !certificate_subst in D;cbn [subst_term replace_zero] in D;rewrite !parameters_inst,!instantiate_shift_term in D.
 exact (D HE H).
Defined.
Definition input_equal G P l E n k I q (HE:derives G (Eq I q)) (H:derives G (certificate P l E n k I)) : derives G (certificate P l E n k q).
Proof.
 pose proof (eq_subst G I q (certificate (rename_parameters Datatypes.S P) (shift_term l) (shift_term E) (shift_term n) (shift_term k) (Var 0))) as D.
 unfold inst in D;rewrite !certificate_subst in D;cbn [subst_term replace_zero] in D;rewrite !parameters_inst,!instantiate_shift_term in D.
 exact (D HE H).
Defined.
End ArithmeticEnvironmentAppendSyntax.
Print Assumptions ArithmeticEnvironmentAppendSyntax.use_at.
Print Assumptions ArithmeticEnvironmentAppendSyntax.introduce.
