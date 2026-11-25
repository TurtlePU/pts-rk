(** Bounded invariant for deriving paired self-readbacks of every literal normal environment. The entry budget and output carrier are computed from the supplied normal-model bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticEnvironmentReadbackProgram ArithmeticEnvironmentReadbackConstructors ArithmeticEnvironmentInvariantProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticNormalQuotation ArithmeticQuoteEnvelopes ArithmeticQuoteOutputSyntax ArithmeticStructuralCallBounds.
Module ArithmeticEnvironmentQuotationSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds.
Record parameters:=EnvironmentQuotationParameters {
 normal_bound:term;
 syntax_table:term;
 syntax_width:term;
 normal_table:term;
 environment_bound:term;
 environment_table:term;
 readback_table:term;
 result_table:term
}.
Definition map_parameters (f:term->term) P:=EnvironmentQuotationParameters (f (normal_bound P)) (f (syntax_table P)) (f (syntax_width P)) (f (normal_table P)) (f (environment_bound P)) (f (environment_table P)) (f (readback_table P)) (f (result_table P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [normal_bound syntax_table syntax_width normal_table environment_bound environment_table readback_table result_table];repeat rewrite H;reflexivity. Qed.
Lemma map_parameters_compose P f g : map_parameters f (map_parameters g P)=map_parameters (fun t=>f (g t)) P.
Proof. destruct P;reflexivity. Qed.
Lemma map_parameters_identity P : map_parameters (fun t=>t) P=P.
Proof. destruct P;reflexivity. Qed.
Definition rename_parameters f:=map_parameters (rename_term f).
Definition subst_parameters f:=map_parameters (subst_term f).
Definition up_parameters n:=rename_parameters (fun i=>n+i).
Lemma up_parameters_rename n P f : rename_parameters (lift_many n f) (up_parameters n P)=up_parameters n (rename_parameters f P).
Proof. unfold up_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply up_rename. Qed.
Lemma up_parameters_subst n P f : subst_parameters (lifts n f) (up_parameters n P)=up_parameters n (subst_parameters f P).
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply lifted_up. Qed.
Lemma parameters_inst P t : subst_parameters (replace_zero t) (rename_parameters Datatypes.S P)=P.
Proof. unfold rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun x=>x) P);[apply map_parameters_ext;intro x;apply instantiate_shift_term|apply map_parameters_identity]. Qed.
Lemma parameters_assign n P a : subst_parameters (assign n a) (up_parameters n P)=P.
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun x=>x) P);[apply map_parameters_ext;intro x;apply assign_up|apply map_parameters_identity]. Qed.
Lemma parameters_shift P f : rename_parameters (lift_rename f) (rename_parameters Datatypes.S P)=
  rename_parameters Datatypes.S (rename_parameters f P).
Proof. unfold rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply rename_shift. Qed.

Definition readback_bound P:=ArithmeticQuoteEnvelopes.limit (normal_bound P).
Definition output_bound P:=ArithmeticEnvironmentReadbackProgram.query (environment_bound P) (environment_bound P) (environment_bound P) (readback_bound P).
Definition input P n E:=ArithmeticEnvironmentInvariantProgram.fact (environment_table P) (Succ (environment_bound P)) n E.
Definition output P n E:=ArithmeticEnvironmentReadbackProgram.fact (result_table P) (Succ (output_bound P)) n E E (readback_bound P).
Definition normal P n t:=fact (normal_table P) (Succ (normal_bound P)) Lookup [n;t].
Definition entry P n t c:=fact (readback_table P) (Succ (readback_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;c;t].
Lemma readback_bound_rename P f : rename_term f (readback_bound P)=readback_bound (rename_parameters f P).
Proof. unfold readback_bound;rewrite ArithmeticQuoteEnvelopes.limit_rename;reflexivity. Qed.
Lemma output_bound_rename P f : rename_term f (output_bound P)=output_bound (rename_parameters f P).
Proof. unfold output_bound;rewrite ArithmeticEnvironmentReadbackProgram.query_rename,readback_bound_rename;reflexivity. Qed.
Lemma input_rename P n E f : rename_formula f (input P n E)=input (rename_parameters f P) (rename_term f n) (rename_term f E).
Proof. unfold input;rewrite ArithmeticEnvironmentInvariantProgram.fact_rename;cbn [rename_term map];rewrite ?output_bound_rename,?readback_bound_rename;reflexivity. Qed.
Lemma output_rename P n E f : rename_formula f (output P n E)=output (rename_parameters f P) (rename_term f n) (rename_term f E).
Proof. unfold output;rewrite ArithmeticEnvironmentReadbackProgram.fact_rename;cbn [rename_term map];rewrite ?output_bound_rename,?readback_bound_rename;reflexivity. Qed.
Lemma normal_rename P n t f : rename_formula f (normal P n t)=normal (rename_parameters f P) (rename_term f n) (rename_term f t).
Proof. unfold normal;rewrite fact_rename;cbn [rename_term map];rewrite ?output_bound_rename,?readback_bound_rename;reflexivity. Qed.
Lemma entry_rename P n t c f : rename_formula f (entry P n t c)=entry (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f c).
Proof. unfold entry;rewrite fact_rename;cbn [rename_term map];rewrite ?output_bound_rename,?readback_bound_rename;reflexivity. Qed.
Lemma readback_bound_subst P f : subst_term f (readback_bound P)=readback_bound (subst_parameters f P).
Proof. unfold readback_bound;rewrite ArithmeticQuoteEnvelopes.limit_subst;reflexivity. Qed.
Lemma output_bound_subst P f : subst_term f (output_bound P)=output_bound (subst_parameters f P).
Proof. unfold output_bound;rewrite ArithmeticEnvironmentReadbackProgram.query_subst,readback_bound_subst;reflexivity. Qed.
Lemma input_subst P n E f : subst_formula f (input P n E)=input (subst_parameters f P) (subst_term f n) (subst_term f E).
Proof. unfold input;rewrite ArithmeticEnvironmentInvariantProgram.fact_subst;cbn [subst_term map];rewrite ?output_bound_subst,?readback_bound_subst;reflexivity. Qed.
Lemma output_subst P n E f : subst_formula f (output P n E)=output (subst_parameters f P) (subst_term f n) (subst_term f E).
Proof. unfold output;rewrite ArithmeticEnvironmentReadbackProgram.fact_subst;cbn [subst_term map];rewrite ?output_bound_subst,?readback_bound_subst;reflexivity. Qed.
Lemma normal_subst P n t f : subst_formula f (normal P n t)=normal (subst_parameters f P) (subst_term f n) (subst_term f t).
Proof. unfold normal;rewrite fact_subst;cbn [subst_term map];rewrite ?output_bound_subst,?readback_bound_subst;reflexivity. Qed.
Lemma entry_subst P n t c f : subst_formula f (entry P n t c)=entry (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f c).
Proof. unfold entry;rewrite fact_subst;cbn [subst_term map];rewrite ?output_bound_subst,?readback_bound_subst;reflexivity. Qed.
Definition conditions P:=And (ArithmeticNormalizedFacts.model (normal_bound P) (syntax_table P) (syntax_width P) (normal_table P) (Succ (normal_bound P))) (And (ArithmeticEnvironmentInvariantProgram.model Lookup (environment_bound P) (normal_table P) (Succ (normal_bound P)) (environment_table P) (Succ (environment_bound P))) (And (ArithmeticNormalizedFacts.model (readback_bound P) (syntax_table P) (syntax_width P) (readback_table P) (Succ (readback_bound P))) (ArithmeticEnvironmentReadbackProgram.model (output_bound P) (readback_table P) (Succ (readback_bound P)) (result_table P) (Succ (output_bound P))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite !ArithmeticNormalizedFacts.model_rename,ArithmeticEnvironmentInvariantProgram.model_rename,ArithmeticEnvironmentReadbackProgram.model_rename;cbn [rename_term];rewrite !readback_bound_rename,output_bound_rename;reflexivity. Qed.
Definition normal_model G P (H:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (normal_bound P) (syntax_table P) (syntax_width P) (normal_table P) (Succ (normal_bound P))).
Proof. eapply and_left;exact H. Defined.
Definition environment_model G P (H:derives G (conditions P)) : derives G (ArithmeticEnvironmentInvariantProgram.model Lookup (environment_bound P) (normal_table P) (Succ (normal_bound P)) (environment_table P) (Succ (environment_bound P))).
Proof. eapply and_left;eapply and_right;exact H. Defined.
Definition readback_model G P (H:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (readback_bound P) (syntax_table P) (syntax_width P) (readback_table P) (Succ (readback_bound P))).
Proof. eapply and_left;eapply and_right;eapply and_right;exact H. Defined.
Definition output_model G P (H:derives G (conditions P)) : derives G (ArithmeticEnvironmentReadbackProgram.model (output_bound P) (readback_table P) (Succ (readback_bound P)) (result_table P) (Succ (output_bound P))).
Proof. eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition input_field G P n E i (HF:derives G (input P n E)) : derives G (Le (nth i [n;E] Zero) (environment_bound P)).
Proof. apply reflects;exact (field_bound G (environment_table P) (Succ (environment_bound P)) Context [n;E] i HF). Defined.
Definition head_bound G P n E (HN:derives G (Le n (environment_bound P))) (HE:derives G (Le E (environment_bound P))) :
 derives G (Le (ArithmeticEnvironmentReadbackProgram.query n E E (readback_bound P)) (output_bound P)).
Proof. apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HN|apply pair_monotone;[exact HE|apply pair_monotone;[exact HE|apply pair_monotone;apply reflexive]]]]. Defined.
Definition point P E n:=Imp (input P n E) (output P n E).
Definition at_code P E:=alls 1 (environment_bound P) (point (up_parameters 1 P) (up 1 E) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P E n : bounded (point P E n).
Proof. apply bounded_imp;apply fact_bounded. Qed.
Lemma at_bounded P E : bounded (at_code P E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P E n f : rename_formula f (point P E n)=point (rename_parameters f P) (rename_term f E) (rename_term f n).
Proof. unfold point;cbn [rename_formula];rewrite input_rename,output_rename;reflexivity. Qed.
Lemma point_subst P E n f : subst_formula f (point P E n)=point (subst_parameters f P) (subst_term f E) (subst_term f n).
Proof. unfold point;cbn [subst_formula];rewrite input_subst,output_subst;reflexivity. Qed.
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

Definition use_at G P E n (HP:derives G (at_code P E)) (HF:derives G (input P n E)) : derives G (output P n E).
Proof.
 pose (f:=fun _ : nat=>n).
 assert (HB:forall z,z<1->derives G (Le (f z) (environment_bound P))) by (intros;exact (input_field G P n E 0 HF)).
 pose proof (assigned 1 G (environment_bound P) _ f HB HP) as H;rewrite point_subst,parameters_assign,assign_up in H.
 exact (imp_elim _ _ _ H HF).
Defined.
Definition quote G P n t (HM:derives G (conditions P)) (HF:derives G (normal P n t)) :
 derives G (ArithmeticQuoteOutputSyntax.certificate true (readback_bound P) (readback_table P) n t).
Proof. eapply ArithmeticNormalQuotation.quote_normal;[exact (normal_model G P HM)|exact (readback_model G P HM)|apply reflexive|exact HF]. Defined.

End ArithmeticEnvironmentQuotationSyntax.
