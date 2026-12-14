(** Fixed original readback-shift setup and actual paired-environment/map models. The output environment carrier is an explicit tuple bound; no entry transport assumption is added. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticReadbackShiftSetup ArithmeticReadbackShift ArithmeticReadbackScopeSyntax ArithmeticEnvironmentReadbackProgram ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticNormalizedProgram ArithmeticEnvironmentReadbackConstructors ArithmeticStructuralCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticUniformReadbackShift ArithmeticReadbackRecoveryBounds ArithmeticNormalizedFacts.
Module ArithmeticFixedEnvironmentReadbackSetup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds.
Record parameters:=FixedEnvironmentReadbackParameters {
 base_bound:term;
 base_table:term;
 read_bound:term;
 read_table:term;
 input_bound:term;
 input_table:term;
 map_bound:term;
 map_table:term;
 target_bound:term;
 target_original:term;
 output_aux_bound:term;
 output_aux:term;
 output_bound:term;
 output_table:term;
 endpoint_bound:term;
 certificate_bound:term
}.
Definition map_parameters (f:term->term) P:=FixedEnvironmentReadbackParameters (f (base_bound P)) (f (base_table P)) (f (read_bound P)) (f (read_table P)) (f (input_bound P)) (f (input_table P)) (f (map_bound P)) (f (map_table P)) (f (target_bound P)) (f (target_original P)) (f (output_aux_bound P)) (f (output_aux P)) (f (output_bound P)) (f (output_table P)) (f (endpoint_bound P)) (f (certificate_bound P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [base_bound base_table read_bound read_table input_bound input_table map_bound map_table target_bound target_original output_aux_bound output_aux output_bound output_table endpoint_bound certificate_bound];repeat rewrite H;reflexivity. Qed.
Lemma map_parameters_compose P f g : map_parameters f (map_parameters g P)=map_parameters (fun t=>f (g t)) P.
Proof. destruct P;reflexivity. Qed.
Lemma map_parameters_identity P : map_parameters (fun t=>t) P=P.
Proof. destruct P;reflexivity. Qed.
Definition rename_parameters f:=map_parameters (rename_term f).
Definition subst_parameters f:=map_parameters (subst_term f).
Definition up_parameters n:=rename_parameters (fun i=>n+i).
Lemma up_parameters_rename n P f : rename_parameters (lift_many n f) (up_parameters n P)=up_parameters n (rename_parameters f P).
Proof. unfold up_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro x;apply up_rename. Qed.
Lemma up_parameters_subst n P f : subst_parameters (lifts n f) (up_parameters n P)=up_parameters n (subst_parameters f P).
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro x;apply lifted_up. Qed.
Lemma parameters_inst P t : subst_parameters (replace_zero t) (rename_parameters Datatypes.S P)=P.
Proof. unfold rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun t=>t) P);[apply map_parameters_ext;intro x;apply instantiate_shift_term|apply map_parameters_identity]. Qed.
Lemma parameters_assign n P a : subst_parameters (assign n a) (up_parameters n P)=P.
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun t=>t) P);[apply map_parameters_ext;intro x;apply assign_up|apply map_parameters_identity]. Qed.
Lemma parameters_shift P f : rename_parameters (lift_rename f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (rename_parameters f P).
Proof. unfold rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro x;apply rename_shift. Qed.
Lemma parameters_lift P f : subst_parameters (lift_subst f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (subst_parameters f P).
Proof. unfold rename_parameters,subst_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro x;apply lift_shift. Qed.
Definition range P:=Add (input_bound P) (map_bound P).
Lemma output_bound_rename P f : rename_term f (output_bound P)=output_bound (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma output_bound_subst P f : subst_term f (output_bound P)=output_bound (subst_parameters f P).
Proof. reflexivity. Qed.
Definition source_reads P n E F b:=ArithmeticEnvironmentReadbackProgram.fact (input_table P) (Succ (input_bound P)) n E F b.
Definition output_reads P n E F b:=ArithmeticEnvironmentReadbackProgram.fact (output_table P) (Succ (output_bound P)) n E F b.
Definition mapped P E F:=fact (map_table P) (Succ (map_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [E;F].
Definition source_read P n t c v:=fact (read_table P) (Succ (read_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;c;v].
Definition output_read P n t c v:=fact (output_aux P) (Succ (output_aux_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;c;v].
Definition shifted P t v:=fact (base_table P) (Succ (base_bound P)) Shift [Zero;t;v].
Lemma source_reads_rename P n E F b f : rename_formula f (source_reads P n E F b)=source_reads (rename_parameters f P) (rename_term f n) (rename_term f E) (rename_term f F) (rename_term f b).
Proof. unfold source_reads;rewrite ArithmeticEnvironmentReadbackProgram.fact_rename;cbn [rename_term map];reflexivity. Qed.
Lemma source_reads_subst P n E F b f : subst_formula f (source_reads P n E F b)=source_reads (subst_parameters f P) (subst_term f n) (subst_term f E) (subst_term f F) (subst_term f b).
Proof. unfold source_reads;rewrite ArithmeticEnvironmentReadbackProgram.fact_subst;cbn [subst_term map];reflexivity. Qed.
Lemma output_reads_rename P n E F b f : rename_formula f (output_reads P n E F b)=output_reads (rename_parameters f P) (rename_term f n) (rename_term f E) (rename_term f F) (rename_term f b).
Proof. unfold output_reads;rewrite ArithmeticEnvironmentReadbackProgram.fact_rename;cbn [rename_term map];rewrite output_bound_rename;reflexivity. Qed.
Lemma output_reads_subst P n E F b f : subst_formula f (output_reads P n E F b)=output_reads (subst_parameters f P) (subst_term f n) (subst_term f E) (subst_term f F) (subst_term f b).
Proof. unfold output_reads;rewrite ArithmeticEnvironmentReadbackProgram.fact_subst;cbn [subst_term map];rewrite output_bound_subst;reflexivity. Qed.
Lemma mapped_rename P E F f : rename_formula f (mapped P E F)=mapped (rename_parameters f P) (rename_term f E) (rename_term f F).
Proof. unfold mapped;rewrite fact_rename;cbn [rename_term map];reflexivity. Qed.
Lemma mapped_subst P E F f : subst_formula f (mapped P E F)=mapped (subst_parameters f P) (subst_term f E) (subst_term f F).
Proof. unfold mapped;rewrite fact_subst;cbn [subst_term map];reflexivity. Qed.
Lemma source_read_rename P n t c v f : rename_formula f (source_read P n t c v)=source_read (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f c) (rename_term f v).
Proof. unfold source_read;rewrite fact_rename;cbn [rename_term map];reflexivity. Qed.
Lemma source_read_subst P n t c v f : subst_formula f (source_read P n t c v)=source_read (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f c) (subst_term f v).
Proof. unfold source_read;rewrite fact_subst;cbn [subst_term map];reflexivity. Qed.
Lemma output_read_rename P n t c v f : rename_formula f (output_read P n t c v)=output_read (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f c) (rename_term f v).
Proof. unfold output_read;rewrite fact_rename;cbn [rename_term map];reflexivity. Qed.
Lemma output_read_subst P n t c v f : subst_formula f (output_read P n t c v)=output_read (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f c) (subst_term f v).
Proof. unfold output_read;rewrite fact_subst;cbn [subst_term map];reflexivity. Qed.
Lemma shifted_rename P t v f : rename_formula f (shifted P t v)=shifted (rename_parameters f P) (rename_term f t) (rename_term f v).
Proof. unfold shifted;rewrite fact_rename;cbn [rename_term map];reflexivity. Qed.
Lemma shifted_subst P t v f : subst_formula f (shifted P t v)=shifted (subst_parameters f P) (subst_term f t) (subst_term f v).
Proof. unfold shifted;rewrite fact_subst;cbn [subst_term map];reflexivity. Qed.
Definition fresh:=unary TVar Zero.
Definition certificate:=unary CVar (atom TVar).
Definition lifted E:=binary GExtend E fresh.
Definition conditions P:=(And (model (base_bound P) (base_table P) (Succ (base_bound P))) (And (ArithmeticNormalizedFacts.model (read_bound P) (base_table P) (Succ (base_bound P)) (read_table P) (Succ (read_bound P))) (And (ArithmeticEnvironmentReadbackProgram.model (input_bound P) (read_table P) (Succ (read_bound P)) (input_table P) (Succ (input_bound P))) (And (ArithmeticHereditaryFacts.model (map_bound P) (base_table P) (Succ (base_bound P)) (map_table P) (Succ (map_bound P))) (And (model (target_bound P) (target_original P) (Succ (target_bound P))) (And (ArithmeticNormalizedFacts.model (output_aux_bound P) (target_original P) (Succ (target_bound P)) (output_aux P) (Succ (output_aux_bound P))) (And (ArithmeticEnvironmentReadbackProgram.model (output_bound P) (output_aux P) (Succ (output_aux_bound P)) (output_table P) (Succ (output_bound P))) (And (Le (ArithmeticReadbackRecoveryBounds.destination (endpoint_bound P) (certificate_bound P)) (target_bound P)) (And (Le (ArithmeticReadbackRecoveryBounds.normal (endpoint_bound P) (certificate_bound P)) (output_aux_bound P)) (And (Le (ArithmeticEnvironmentReadbackProgram.query (endpoint_bound P) (endpoint_bound P) (endpoint_bound P) (certificate_bound P)) (output_bound P)) (And (Le (invoke Natural [Zero;Zero]) (target_bound P)) (And (Le (invoke Scope [endpoint_bound P;fresh]) (target_bound P)) (And (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadA [endpoint_bound P;fresh;atom TVar;fresh]) (output_aux_bound P)) (And (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadN [endpoint_bound P;fresh;certificate;fresh]) (output_aux_bound P)) (Eq Zero Zero))))))))))))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite !model_rename,!ArithmeticNormalizedFacts.model_rename,
 !ArithmeticEnvironmentReadbackProgram.model_rename,ArithmeticHereditaryFacts.model_rename,
 ArithmeticReadbackRecoveryBounds.destination_rename,ArithmeticReadbackRecoveryBounds.normal_rename,
 ArithmeticEnvironmentReadbackProgram.query_rename;unfold ArithmeticNormalizedProgram.query;rewrite !invoke_rename;reflexivity. Qed.
Definition original_model G P (HM:derives G (conditions P)) : derives G (model (base_bound P) (base_table P) (Succ (base_bound P))).
Proof. do 0 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition read_model G P (HM:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (read_bound P) (base_table P) (Succ (base_bound P)) (read_table P) (Succ (read_bound P))).
Proof. do 1 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition source_model G P (HM:derives G (conditions P)) : derives G (ArithmeticEnvironmentReadbackProgram.model (input_bound P) (read_table P) (Succ (read_bound P)) (input_table P) (Succ (input_bound P))).
Proof. do 2 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition map_model G P (HM:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (map_bound P) (base_table P) (Succ (base_bound P)) (map_table P) (Succ (map_bound P))).
Proof. do 3 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition target_original_model G P (HM:derives G (conditions P)) : derives G (model (target_bound P) (target_original P) (Succ (target_bound P))).
Proof. do 4 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition target_read_model G P (HM:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (output_aux_bound P) (target_original P) (Succ (target_bound P)) (output_aux P) (Succ (output_aux_bound P))).
Proof. do 5 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition output_model G P (HM:derives G (conditions P)) : derives G (ArithmeticEnvironmentReadbackProgram.model (output_bound P) (output_aux P) (Succ (output_aux_bound P)) (output_table P) (Succ (output_bound P))).
Proof. do 6 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition original_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticReadbackRecoveryBounds.destination (endpoint_bound P) (certificate_bound P)) (target_bound P)).
Proof. do 7 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition normal_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticReadbackRecoveryBounds.normal (endpoint_bound P) (certificate_bound P)) (output_aux_bound P)).
Proof. do 8 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition output_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticEnvironmentReadbackProgram.query (endpoint_bound P) (endpoint_bound P) (endpoint_bound P) (certificate_bound P)) (output_bound P)).
Proof. do 9 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition fresh_number_capacity G P (HM:derives G (conditions P)) : derives G (Le (invoke Natural [Zero;Zero]) (target_bound P)).
Proof. do 10 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition fresh_scope_capacity G P (HM:derives G (conditions P)) : derives G (Le (invoke Scope [endpoint_bound P;fresh]) (target_bound P)).
Proof. do 11 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition fresh_atomic_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadA [endpoint_bound P;fresh;atom TVar;fresh]) (output_aux_bound P)).
Proof. do 12 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition fresh_normal_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadN [endpoint_bound P;fresh;certificate;fresh]) (output_aux_bound P)).
Proof. do 13 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
End ArithmeticFixedEnvironmentReadbackSetup.
Print Assumptions ArithmeticFixedEnvironmentReadbackSetup.output_capacity.
