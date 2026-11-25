(** Fixed original readback-shift setup and actual paired-environment/map models. The output environment carrier is an explicit tuple bound; no entry transport assumption is added. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticReadbackShiftSetup ArithmeticReadbackShift ArithmeticReadbackScopeSyntax ArithmeticEnvironmentReadbackProgram ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticNormalizedProgram ArithmeticEnvironmentReadbackConstructors ArithmeticStructuralCallBounds.
Module ArithmeticEnvironmentReadbackShiftSetup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds.
Record parameters:=EnvironmentReadbackShiftParameters {
 shift_setup:ArithmeticReadbackShiftSetup.parameters;
 input_bound:term;
 input_table:term;
 map_bound:term;
 map_table:term;
 output_table:term
}.
Definition map_parameters (f:term->term) P:=EnvironmentReadbackShiftParameters (ArithmeticReadbackShiftSetup.map_parameters f (shift_setup P)) (f (input_bound P)) (f (input_table P)) (f (map_bound P)) (f (map_table P)) (f (output_table P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [shift_setup input_bound input_table map_bound map_table output_table];rewrite !H;f_equal;apply ArithmeticReadbackShiftSetup.map_parameters_ext;exact H. Qed.
Lemma map_parameters_compose P f g : map_parameters f (map_parameters g P)=map_parameters (fun t=>f (g t)) P.
Proof. destruct P;unfold map_parameters;cbn [shift_setup input_bound input_table map_bound map_table output_table];rewrite ArithmeticReadbackShiftSetup.map_parameters_compose;reflexivity. Qed.
Lemma map_parameters_identity P : map_parameters (fun t=>t) P=P.
Proof. destruct P;unfold map_parameters;cbn [shift_setup input_bound input_table map_bound map_table output_table];rewrite ArithmeticReadbackShiftSetup.map_parameters_identity;reflexivity. Qed.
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
Lemma parameters_shift P f : rename_parameters (lift_rename f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (rename_parameters f P).
Proof. unfold rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply rename_shift. Qed.
Lemma parameters_lift P f : subst_parameters (lift_subst f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (subst_parameters f P).
Proof. unfold subst_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply lift_shift. Qed.


Definition range P:=Add (input_bound P) (map_bound P).
Definition field_limit P:=Succ (Add (range P) (binary GExtend (map_bound P) (unary TVar Zero))).
Definition output_bound P:=ArithmeticEnvironmentReadbackProgram.query (field_limit P) (field_limit P) (field_limit P) (field_limit P).
Lemma output_bound_rename P f : rename_term f (output_bound P)=output_bound (rename_parameters f P).
Proof. unfold output_bound;rewrite ArithmeticEnvironmentReadbackProgram.query_rename;reflexivity. Qed.
Lemma output_bound_subst P f : subst_term f (output_bound P)=output_bound (subst_parameters f P).
Proof. unfold output_bound;rewrite ArithmeticEnvironmentReadbackProgram.query_subst;reflexivity. Qed.
Definition source_reads P n E F b:=ArithmeticEnvironmentReadbackProgram.fact (input_table P) (Succ (input_bound P)) n E F b.
Definition output_reads P n E F b:=ArithmeticEnvironmentReadbackProgram.fact (output_table P) (Succ (output_bound P)) n E F b.
Definition mapped P E F:=fact (map_table P) (Succ (map_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [E;F].
Definition source_read P n t c v:=fact (ArithmeticReadbackShiftSetup.src_aux (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.src_bound (shift_setup P))) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;c;v].
Definition output_read P n t c v:=fact (ArithmeticReadbackShiftSetup.out_aux (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.out_aux_bound (shift_setup P))) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;c;v].
Definition shifted P t v:=fact (ArithmeticReadbackShiftSetup.shift_table (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.shift_bound (shift_setup P))) Shift [Zero;t;v].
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
Definition conditions P:=And (ArithmeticReadbackShiftSetup.conditions (shift_setup P)) (And (ArithmeticEnvironmentReadbackProgram.model (input_bound P) (ArithmeticReadbackShiftSetup.src_aux (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.src_bound (shift_setup P))) (input_table P) (Succ (input_bound P))) (And (ArithmeticHereditaryFacts.model (map_bound P) (ArithmeticReadbackShiftSetup.shift_table (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.shift_bound (shift_setup P))) (map_table P) (Succ (map_bound P))) (ArithmeticEnvironmentReadbackProgram.model (output_bound P) (ArithmeticReadbackShiftSetup.out_aux (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.out_aux_bound (shift_setup P))) (output_table P) (Succ (output_bound P))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite ArithmeticReadbackShiftSetup.conditions_rename,!ArithmeticEnvironmentReadbackProgram.model_rename,ArithmeticHereditaryFacts.model_rename;cbn [rename_term];rewrite !output_bound_rename;reflexivity. Qed.
Definition shift_conditions G P (H:derives G (conditions P)) : derives G (ArithmeticReadbackShiftSetup.conditions (shift_setup P)).
Proof. eapply and_left;exact H. Defined.
Definition source_model G P (H:derives G (conditions P)) : derives G (ArithmeticEnvironmentReadbackProgram.model (input_bound P) (ArithmeticReadbackShiftSetup.src_aux (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.src_bound (shift_setup P))) (input_table P) (Succ (input_bound P))).
Proof. eapply and_left;eapply and_right;exact H. Defined.
Definition map_model G P (H:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (map_bound P) (ArithmeticReadbackShiftSetup.shift_table (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.shift_bound (shift_setup P))) (map_table P) (Succ (map_bound P))).
Proof. eapply and_left;eapply and_right;eapply and_right;exact H. Defined.
Definition output_model G P (H:derives G (conditions P)) : derives G (ArithmeticEnvironmentReadbackProgram.model (output_bound P) (ArithmeticReadbackShiftSetup.out_aux (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.out_aux_bound (shift_setup P))) (output_table P) (Succ (output_bound P))).
Proof. eapply and_right;eapply and_right;eapply and_right;exact H. Defined.

End ArithmeticEnvironmentReadbackShiftSetup.
