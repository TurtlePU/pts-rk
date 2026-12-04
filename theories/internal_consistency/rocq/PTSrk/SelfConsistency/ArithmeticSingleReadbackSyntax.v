(** Singleton environment setup reuses actual identity functionality, normal-environment quotation and the existing constructor capacities. The readback graph bound and certificate budget are computed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticEnvironmentQuotationSyntax ArithmeticEnvironmentQuotation ArithmeticEnvironmentReadbackProgram ArithmeticEnvironmentReadbackConstructors ArithmeticNormalIdentity ArithmeticNormalEnvironmentBounds ArithmeticIdentityEnvironmentFunctionality ArithmeticPushEnvironmentViews ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticStructuralCallBounds ArithmeticNormalizedProgram ArithmeticNormalizedFacts.
Module ArithmeticSingleReadbackSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds.
Record parameters:=SingleReadbackParameters {
 syntax_bound:term;
 normal_bound:term;
 worker_bound:term;
 environment_bound:term;
 syntax_table:term;
 normal_table:term;
 environment_table:term;
 worker_table:term;
 readback_table:term;
 result_table:term
}.
Definition map_parameters (f:term->term) P:=SingleReadbackParameters (f (syntax_bound P)) (f (normal_bound P)) (f (worker_bound P)) (f (environment_bound P)) (f (syntax_table P)) (f (normal_table P)) (f (environment_table P)) (f (worker_table P)) (f (readback_table P)) (f (result_table P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [syntax_bound normal_bound worker_bound environment_bound syntax_table normal_table environment_table worker_table readback_table result_table];repeat rewrite H;reflexivity. Qed.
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

Definition quoting P:=ArithmeticEnvironmentQuotationSyntax.EnvironmentQuotationParameters
 (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) (normal_table P)
 (environment_bound P) (environment_table P) (readback_table P) (result_table P).
Definition budget P:=ArithmeticEnvironmentQuotationSyntax.readback_bound (quoting P).
Definition bound P:=ArithmeticEnvironmentQuotationSyntax.output_bound (quoting P).
Definition reads P n E F:=ArithmeticEnvironmentReadbackProgram.fact (result_table P) (Succ (bound P)) n E F (budget P).
Definition readback P n u c v:=fact (readback_table P) (Succ (budget P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;u;c;v].
Definition pushed P n u E:=fact (worker_table P) (Succ (worker_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Push) [Zero;n;u;E].
Definition identity P n E:=fact (worker_table P) (Succ (worker_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Identity) [n;E].
Definition base P n u D E:=ArithmeticPushEnvironmentViews.base (worker_table P) (Succ (worker_bound P)) n u D E.
Lemma quoting_rename P f : ArithmeticEnvironmentQuotationSyntax.rename_parameters f (quoting P)=quoting (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma budget_rename P f : rename_term f (budget P)=budget (rename_parameters f P).
Proof. unfold budget;rewrite ArithmeticEnvironmentQuotationSyntax.readback_bound_rename,quoting_rename;reflexivity. Qed.
Lemma bound_rename P f : rename_term f (bound P)=bound (rename_parameters f P).
Proof. unfold bound;rewrite ArithmeticEnvironmentQuotationSyntax.output_bound_rename,quoting_rename;reflexivity. Qed.
Lemma reads_rename P n E F f : rename_formula f (reads P n E F)=reads (rename_parameters f P) (rename_term f n) (rename_term f E) (rename_term f F).
Proof. unfold reads;rewrite ArithmeticEnvironmentReadbackProgram.fact_rename;cbn [rename_term map];rewrite ?budget_rename,?bound_rename;reflexivity. Qed.
Lemma readback_rename P n u c v f : rename_formula f (readback P n u c v)=readback (rename_parameters f P) (rename_term f n) (rename_term f u) (rename_term f c) (rename_term f v).
Proof. unfold readback;rewrite fact_rename;cbn [rename_term map];rewrite ?budget_rename,?bound_rename;reflexivity. Qed.
Lemma pushed_rename P n u E f : rename_formula f (pushed P n u E)=pushed (rename_parameters f P) (rename_term f n) (rename_term f u) (rename_term f E).
Proof. unfold pushed;rewrite fact_rename;cbn [rename_term map];rewrite ?budget_rename,?bound_rename;reflexivity. Qed.
Lemma identity_rename P n E f : rename_formula f (identity P n E)=identity (rename_parameters f P) (rename_term f n) (rename_term f E).
Proof. unfold identity;rewrite fact_rename;cbn [rename_term map];rewrite ?budget_rename,?bound_rename;reflexivity. Qed.
Lemma base_rename P n u D E f : rename_formula f (base P n u D E)=base (rename_parameters f P) (rename_term f n) (rename_term f u) (rename_term f D) (rename_term f E).
Proof. unfold base;rewrite ArithmeticPushEnvironmentViews.base_rename;cbn [rename_term map];rewrite ?budget_rename,?bound_rename;reflexivity. Qed.
Lemma quoting_subst P f : ArithmeticEnvironmentQuotationSyntax.subst_parameters f (quoting P)=quoting (subst_parameters f P).
Proof. reflexivity. Qed.
Lemma budget_subst P f : subst_term f (budget P)=budget (subst_parameters f P).
Proof. unfold budget;rewrite ArithmeticEnvironmentQuotationSyntax.readback_bound_subst,quoting_subst;reflexivity. Qed.
Lemma bound_subst P f : subst_term f (bound P)=bound (subst_parameters f P).
Proof. unfold bound;rewrite ArithmeticEnvironmentQuotationSyntax.output_bound_subst,quoting_subst;reflexivity. Qed.
Lemma reads_subst P n E F f : subst_formula f (reads P n E F)=reads (subst_parameters f P) (subst_term f n) (subst_term f E) (subst_term f F).
Proof. unfold reads;rewrite ArithmeticEnvironmentReadbackProgram.fact_subst;cbn [subst_term map];rewrite ?budget_subst,?bound_subst;reflexivity. Qed.
Lemma readback_subst P n u c v f : subst_formula f (readback P n u c v)=readback (subst_parameters f P) (subst_term f n) (subst_term f u) (subst_term f c) (subst_term f v).
Proof. unfold readback;rewrite fact_subst;cbn [subst_term map];rewrite ?budget_subst,?bound_subst;reflexivity. Qed.
Lemma pushed_subst P n u E f : subst_formula f (pushed P n u E)=pushed (subst_parameters f P) (subst_term f n) (subst_term f u) (subst_term f E).
Proof. unfold pushed;rewrite fact_subst;cbn [subst_term map];rewrite ?budget_subst,?bound_subst;reflexivity. Qed.
Lemma identity_subst P n E f : subst_formula f (identity P n E)=identity (subst_parameters f P) (subst_term f n) (subst_term f E).
Proof. unfold identity;rewrite fact_subst;cbn [subst_term map];rewrite ?budget_subst,?bound_subst;reflexivity. Qed.
Lemma base_subst P n u D E f : subst_formula f (base P n u D E)=base (subst_parameters f P) (subst_term f n) (subst_term f u) (subst_term f D) (subst_term f E).
Proof. unfold base;rewrite ArithmeticPushEnvironmentViews.base_subst;cbn [subst_term map];rewrite ?budget_subst,?bound_subst;reflexivity. Qed.
Definition conditions P:=And (ArithmeticEnvironmentQuotationSyntax.conditions (quoting P)) (And (model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P))) (And (ArithmeticHereditaryFacts.model (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))) (ArithmeticNormalEnvironmentBounds.cover (syntax_bound P) (normal_bound P) (worker_bound P) (environment_bound P) (worker_bound P)))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite ArithmeticEnvironmentQuotationSyntax.conditions_rename,model_rename,ArithmeticHereditaryFacts.model_rename,ArithmeticNormalEnvironmentBounds.cover_rename,quoting_rename;reflexivity. Qed.
Definition quotation_conditions G P (H:derives G (conditions P)) : derives G (ArithmeticEnvironmentQuotationSyntax.conditions (quoting P)).
Proof. eapply and_left;exact H. Defined.
Definition original_model G P (H:derives G (conditions P)) : derives G (model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P))).
Proof. eapply and_left;eapply and_right;exact H. Defined.
Definition worker_model G P (H:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))).
Proof. eapply and_left;eapply and_right;eapply and_right;exact H. Defined.
Definition capacity G P (H:derives G (conditions P)) : derives G (ArithmeticNormalEnvironmentBounds.cover (syntax_bound P) (normal_bound P) (worker_bound P) (environment_bound P) (worker_bound P)).
Proof. eapply and_right;eapply and_right;eapply and_right;exact H. Defined.
Definition worker_cover G P (HM:derives G (conditions P)) : derives G (Le (worker_bound P) (environment_bound P)).
Proof.
 eapply transitive;[exact (call_field G Context [Succ (worker_bound P);worker_bound P] 1)|].
 eapply and_right;eapply and_right;eapply and_right;exact (capacity G P HM).
Defined.
Definition push_field G P n u E i (HF:derives G (pushed P n u E)) : derives G (Le (nth i [Zero;n;u;E] Zero) (worker_bound P)).
Proof. apply reflects;exact (field_bound G (worker_table P) (Succ (worker_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Push) [Zero;n;u;E] i HF). Defined.
Definition head_bound G P n u v E F (HM:derives G (conditions P)) (HE:derives G (pushed P n u E)) (HF:derives G (pushed P n v F)) :
 derives G (Le (ArithmeticEnvironmentReadbackProgram.query n E F (budget P)) (bound P)).
Proof.
 pose proof (worker_cover G P HM) as HW.
 apply pair_monotone;[apply reflexive|apply pair_monotone;[|apply pair_monotone;[|apply pair_monotone;[|apply pair_monotone;apply reflexive]]]].
 - eapply transitive;[exact (push_field G P n u E 1 HE)|exact HW].
 - eapply transitive;[exact (push_field G P n u E 3 HE)|exact HW].
 - eapply transitive;[exact (push_field G P n v F 3 HF)|exact HW].
Defined.
Definition identity_reads G P n D (HM:derives G (conditions P)) (HI:derives G (identity P n D)) : derives G (reads P n D D).
Proof.
 pose proof (quotation_conditions G P HM) as HQ.
 apply (ArithmeticEnvironmentQuotation.environment_quote G (quoting P) D n HQ).
 exact (ArithmeticNormalIdentity.identity_normal G (syntax_bound P) (normal_bound P) (worker_bound P) (environment_bound P)
   (syntax_table P) (normal_table P) (environment_table P) (worker_table P) n D
   (original_model G P HM) (ArithmeticEnvironmentQuotationSyntax.normal_model G (quoting P) HQ)
   (ArithmeticEnvironmentQuotationSyntax.environment_model G (quoting P) HQ)
   (worker_model G P HM) (capacity G P HM) HI).
Defined.

End ArithmeticSingleReadbackSyntax.
