(** Fixed models for mass-supported environment shifting. Only actual
    models and numeric capacities are premises. The environment length is
    the bounded induction parameter; no finite support graph is introduced. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticCertificateMassProgram ArithmeticReadbackMassCarrier ArithmeticReadbackMassQueries ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticBoundedBlockSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportSyntax
 ArithmeticReadbackSupportEntry ArithmeticHornProofs ArithmeticEnvironmentScopeCases ArithmeticEnvironmentLookupViews
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticEnvironmentReadbackProgram.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentLookupReconstruction
 ArithmeticHereditaryConstructors ArithmeticStructuralCallBounds ArithmeticCallSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportProjection
 ArithmeticReadbackSupportEnvironment ArithmeticReadbackRecoveryBounds ArithmeticInductionSyntax.
Module ArithmeticReadbackSupportShiftSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticWitnessAssignments.ArithmeticWitnessAssignments StructuralCodes.
Import ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticReadbackSupportSyntax.ArithmeticReadbackSupportSyntax.
Import ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax.
Import ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Record parameters:=SupportShiftParameters { mass_resource:term; mass_table:term; base_bound:term; base_table:term; read_bound:term; read_table:term; map_bound:term; map_table:term; target_bound:term; target_table:term; output_bound:term; output_table:term; endpoint_bound:term }.
Definition map_parameters (f:term->term) P:=SupportShiftParameters (f (mass_resource P)) (f (mass_table P)) (f (base_bound P)) (f (base_table P)) (f (read_bound P)) (f (read_table P)) (f (map_bound P)) (f (map_table P)) (f (target_bound P)) (f (target_table P)) (f (output_bound P)) (f (output_table P)) (f (endpoint_bound P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn [mass_resource mass_table base_bound base_table read_bound read_table map_bound map_table target_bound target_table output_bound output_table endpoint_bound];repeat rewrite H;reflexivity. Qed.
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
Definition conditions P:=(And (ArithmeticCertificateMassProgram.model (carrier (mass_resource P)) (mass_table P)) (And (model (base_bound P) (base_table P) (Succ (base_bound P))) (And (ArithmeticNormalizedFacts.model (read_bound P) (base_table P) (Succ (base_bound P)) (read_table P) (Succ (read_bound P))) (And (ArithmeticHereditaryFacts.model (map_bound P) (base_table P) (Succ (base_bound P)) (map_table P) (Succ (map_bound P))) (And (model (target_bound P) (target_table P) (Succ (target_bound P))) (And (ArithmeticNormalizedFacts.model (output_bound P) (target_table P) (Succ (target_bound P)) (output_table P) (Succ (output_bound P))) (And (Le (ArithmeticReadbackSupportProjection.head_limit (endpoint_bound P)) (map_bound P)) (And (Le (ArithmeticReadbackRecoveryBounds.destination (endpoint_bound P) (code_limit (mass_resource P))) (target_bound P)) (And (Le (ArithmeticReadbackRecoveryBounds.normal (endpoint_bound P) (code_limit (mass_resource P))) (output_bound P)) (Eq Zero Zero)))))))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite ArithmeticCertificateMassProgram.model_rename,
 !model_rename,!ArithmeticNormalizedFacts.model_rename,ArithmeticHereditaryFacts.model_rename,
 ArithmeticReadbackSupportProjection.head_limit_rename,ArithmeticReadbackRecoveryBounds.destination_rename,
 ArithmeticReadbackRecoveryBounds.normal_rename,carrier_rename,!code_limit_rename;reflexivity. Qed.
Definition mass_model G P (HM:derives G (conditions P)) : derives G (ArithmeticCertificateMassProgram.model (carrier (mass_resource P)) (mass_table P)).
Proof. do 0 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition original_model G P (HM:derives G (conditions P)) : derives G (model (base_bound P) (base_table P) (Succ (base_bound P))).
Proof. do 1 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition read_model G P (HM:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (read_bound P) (base_table P) (Succ (base_bound P)) (read_table P) (Succ (read_bound P))).
Proof. do 2 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition map_model G P (HM:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (map_bound P) (base_table P) (Succ (base_bound P)) (map_table P) (Succ (map_bound P))).
Proof. do 3 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition target_model G P (HM:derives G (conditions P)) : derives G (model (target_bound P) (target_table P) (Succ (target_bound P))).
Proof. do 4 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition output_model G P (HM:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (output_bound P) (target_table P) (Succ (target_bound P)) (output_table P) (Succ (output_bound P))).
Proof. do 5 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition lookup_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticReadbackSupportProjection.head_limit (endpoint_bound P)) (map_bound P)).
Proof. do 6 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition original_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticReadbackRecoveryBounds.destination (endpoint_bound P) (code_limit (mass_resource P))) (target_bound P)).
Proof. do 7 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition read_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticReadbackRecoveryBounds.normal (endpoint_bound P) (code_limit (mass_resource P))) (output_bound P)).
Proof. do 8 apply and_right in HM;exact (and_left _ _ _ HM). Defined.
Definition source P n k E F b:=ArithmeticReadbackSupportSyntax.environment (mass_resource P) (mass_table P) (read_bound P) (read_table P) (map_bound P) (map_table P) n k E F b.
Lemma source_rename P n k E F b f : rename_formula f (source P n k E F b)=source (rename_parameters f P) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f F) (rename_term f b).
Proof. unfold source;rewrite ArithmeticReadbackSupportSyntax.environment_rename;reflexivity. Qed.
Lemma source_subst P n k E F b f : subst_formula f (source P n k E F b)=source (subst_parameters f P) (subst_term f n) (subst_term f k) (subst_term f E) (subst_term f F) (subst_term f b).
Proof. unfold source;rewrite ArithmeticReadbackSupportSyntax.environment_subst;reflexivity. Qed.
Definition target P n k E F b:=ArithmeticReadbackSupportSyntax.environment (mass_resource P) (mass_table P) (output_bound P) (output_table P) (map_bound P) (map_table P) n k E F b.
Lemma target_rename P n k E F b f : rename_formula f (target P n k E F b)=target (rename_parameters f P) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f F) (rename_term f b).
Proof. unfold target;rewrite ArithmeticReadbackSupportSyntax.environment_rename;reflexivity. Qed.
Lemma target_subst P n k E F b f : subst_formula f (target P n k E F b)=target (subst_parameters f P) (subst_term f n) (subst_term f k) (subst_term f E) (subst_term f F) (subst_term f b).
Proof. unfold target;rewrite ArithmeticReadbackSupportSyntax.environment_subst;reflexivity. Qed.
Definition source_entry P n t v b:=ArithmeticReadbackSupportSyntax.certificate (mass_resource P) (mass_table P) (read_bound P) (read_table P) n t v b.
Lemma source_entry_rename P n t v b f : rename_formula f (source_entry P n t v b)=source_entry (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f v) (rename_term f b).
Proof. unfold source_entry;rewrite ArithmeticReadbackSupportSyntax.certificate_rename;reflexivity. Qed.
Lemma source_entry_subst P n t v b f : subst_formula f (source_entry P n t v b)=source_entry (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f v) (subst_term f b).
Proof. unfold source_entry;rewrite ArithmeticReadbackSupportSyntax.certificate_subst;reflexivity. Qed.
Definition target_entry P n t v b:=ArithmeticReadbackSupportSyntax.certificate (mass_resource P) (mass_table P) (output_bound P) (output_table P) n t v b.
Lemma target_entry_rename P n t v b f : rename_formula f (target_entry P n t v b)=target_entry (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f v) (rename_term f b).
Proof. unfold target_entry;rewrite ArithmeticReadbackSupportSyntax.certificate_rename;reflexivity. Qed.
Lemma target_entry_subst P n t v b f : subst_formula f (target_entry P n t v b)=target_entry (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f v) (subst_term f b).
Proof. unfold target_entry;rewrite ArithmeticReadbackSupportSyntax.certificate_subst;reflexivity. Qed.
Definition mapped P E F:=fact (map_table P) (Succ (map_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [E;F].
Lemma mapped_rename P E F f : rename_formula f (mapped P E F)=mapped (rename_parameters f P) (rename_term f E) (rename_term f F).
Proof. unfold mapped;rewrite fact_rename;reflexivity. Qed.
Lemma mapped_subst P E F f : subst_formula f (mapped P E F)=mapped (subst_parameters f P) (subst_term f E) (subst_term f F).
Proof. unfold mapped;rewrite fact_subst;reflexivity. Qed.
Definition shifted P t v:=fact (base_table P) (Succ (base_bound P)) Shift [Zero;t;v].
Lemma shifted_rename P t v f : rename_formula f (shifted P t v)=shifted (rename_parameters f P) (rename_term f t) (rename_term f v).
Proof. unfold shifted;rewrite fact_rename;reflexivity. Qed.
Lemma shifted_subst P t v f : subst_formula f (shifted P t v)=shifted (subst_parameters f P) (subst_term f t) (subst_term f v).
Proof. unfold shifted;rewrite fact_subst;reflexivity. Qed.
Definition post P n k E F b X Y:=(And (Le (Succ n) (endpoint_bound P)) (And (Le (k) (endpoint_bound P)) (And (Le (E) (endpoint_bound P)) (And (Le (F) (endpoint_bound P)) (And (Le (X) (endpoint_bound P)) (And (Le (Y) (endpoint_bound P)) (And (Le (b) (mass_limit (mass_resource P))) (Eq Zero Zero)))))))).
Lemma post_rename P n k E F b X Y f : rename_formula f (post P n k E F b X Y)=post (rename_parameters f P) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f F) (rename_term f b) (rename_term f X) (rename_term f Y).
Proof. reflexivity. Qed.
Lemma post_subst P n k E F b X Y f : subst_formula f (post P n k E F b X Y)=post (subst_parameters f P) (subst_term f n) (subst_term f k) (subst_term f E) (subst_term f F) (subst_term f b) (subst_term f X) (subst_term f Y).
Proof. reflexivity. Qed.
Definition post_context G P n k E F b X Y (HP:derives G (post P n k E F b X Y)) : derives G (Le (Succ n) (endpoint_bound P)).
Proof. do 0 apply and_right in HP;exact (and_left _ _ _ HP). Defined.
Definition post_length G P n k E F b X Y (HP:derives G (post P n k E F b X Y)) : derives G (Le (k) (endpoint_bound P)).
Proof. do 1 apply and_right in HP;exact (and_left _ _ _ HP). Defined.
Definition post_source_left G P n k E F b X Y (HP:derives G (post P n k E F b X Y)) : derives G (Le (E) (endpoint_bound P)).
Proof. do 2 apply and_right in HP;exact (and_left _ _ _ HP). Defined.
Definition post_source_right G P n k E F b X Y (HP:derives G (post P n k E F b X Y)) : derives G (Le (F) (endpoint_bound P)).
Proof. do 3 apply and_right in HP;exact (and_left _ _ _ HP). Defined.
Definition post_target_left G P n k E F b X Y (HP:derives G (post P n k E F b X Y)) : derives G (Le (X) (endpoint_bound P)).
Proof. do 4 apply and_right in HP;exact (and_left _ _ _ HP). Defined.
Definition post_target_right G P n k E F b X Y (HP:derives G (post P n k E F b X Y)) : derives G (Le (Y) (endpoint_bound P)).
Proof. do 5 apply and_right in HP;exact (and_left _ _ _ HP). Defined.
Definition post_budget G P n k E F b X Y (HP:derives G (post P n k E F b X Y)) : derives G (Le (b) (mass_limit (mass_resource P))).
Proof. do 6 apply and_right in HP;exact (and_left _ _ _ HP). Defined.
Definition source_E_equal G P n k E F b z (EQ:derives G (Eq E z))
 (HF:derives G (source P n k E F b)) : derives G (source P n k z F b).
Proof. pose proof (eq_subst G E z (source (rename_parameters Datatypes.S P) (shift_term n) (shift_term k) (Var 0) (shift_term F) (shift_term b))) as D.
 unfold inst in D;rewrite !source_subst,!parameters_inst,!instantiate_shift_term in D;cbn [subst_term replace_zero] in D;exact (D EQ HF). Defined.
Definition source_F_equal G P n k E F b z (EQ:derives G (Eq F z))
 (HF:derives G (source P n k E F b)) : derives G (source P n k E z b).
Proof. pose proof (eq_subst G F z (source (rename_parameters Datatypes.S P) (shift_term n) (shift_term k) (shift_term E) (Var 0) (shift_term b))) as D.
 unfold inst in D;rewrite !source_subst,!parameters_inst,!instantiate_shift_term in D;cbn [subst_term replace_zero] in D;exact (D EQ HF). Defined.
Definition target_E_equal G P n k E F b z (EQ:derives G (Eq E z))
 (HF:derives G (target P n k E F b)) : derives G (target P n k z F b).
Proof. pose proof (eq_subst G E z (target (rename_parameters Datatypes.S P) (shift_term n) (shift_term k) (Var 0) (shift_term F) (shift_term b))) as D.
 unfold inst in D;rewrite !target_subst,!parameters_inst,!instantiate_shift_term in D;cbn [subst_term replace_zero] in D;exact (D EQ HF). Defined.
Definition target_F_equal G P n k E F b z (EQ:derives G (Eq F z))
 (HF:derives G (target P n k E F b)) : derives G (target P n k E z b).
Proof. pose proof (eq_subst G F z (target (rename_parameters Datatypes.S P) (shift_term n) (shift_term k) (shift_term E) (Var 0) (shift_term b))) as D.
 unfold inst in D;rewrite !target_subst,!parameters_inst,!instantiate_shift_term in D;cbn [subst_term replace_zero] in D;exact (D EQ HF). Defined.
Definition post_E_equal G P n k E F b X Y z (EQ:derives G (Eq E z))
 (HF:derives G (post P n k E F b X Y)) : derives G (post P n k z F b X Y).
Proof. pose proof (eq_subst G E z (post (rename_parameters Datatypes.S P) (shift_term n) (shift_term k) (Var 0) (shift_term F) (shift_term b) (shift_term X) (shift_term Y))) as D.
 unfold inst in D;rewrite !post_subst,!parameters_inst,!instantiate_shift_term in D;cbn [subst_term replace_zero] in D;exact (D EQ HF). Defined.
Definition post_F_equal G P n k E F b X Y z (EQ:derives G (Eq F z))
 (HF:derives G (post P n k E F b X Y)) : derives G (post P n k E z b X Y).
Proof. pose proof (eq_subst G F z (post (rename_parameters Datatypes.S P) (shift_term n) (shift_term k) (shift_term E) (Var 0) (shift_term b) (shift_term X) (shift_term Y))) as D.
 unfold inst in D;rewrite !post_subst,!parameters_inst,!instantiate_shift_term in D;cbn [subst_term replace_zero] in D;exact (D EQ HF). Defined.
Definition post_X_equal G P n k E F b X Y z (EQ:derives G (Eq X z))
 (HF:derives G (post P n k E F b X Y)) : derives G (post P n k E F b z Y).
Proof. pose proof (eq_subst G X z (post (rename_parameters Datatypes.S P) (shift_term n) (shift_term k) (shift_term E) (shift_term F) (shift_term b) (Var 0) (shift_term Y))) as D.
 unfold inst in D;rewrite !post_subst,!parameters_inst,!instantiate_shift_term in D;cbn [subst_term replace_zero] in D;exact (D EQ HF). Defined.
Definition post_Y_equal G P n k E F b X Y z (EQ:derives G (Eq Y z))
 (HF:derives G (post P n k E F b X Y)) : derives G (post P n k E F b X z).
Proof. pose proof (eq_subst G Y z (post (rename_parameters Datatypes.S P) (shift_term n) (shift_term k) (shift_term E) (shift_term F) (shift_term b) (shift_term X) (Var 0))) as D.
 unfold inst in D;rewrite !post_subst,!parameters_inst,!instantiate_shift_term in D;cbn [subst_term replace_zero] in D;exact (D EQ HF). Defined.
Definition range P:=Add (endpoint_bound P) (mass_limit (mass_resource P)).
Lemma range_rename P f : rename_term f (range P)=range (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma range_subst P f : subst_term f (range P)=range (subst_parameters f P).
Proof. reflexivity. Qed.
Definition point P k n E F b X Y:=Imp (source P n k E F b)
 (Imp (mapped P E X) (Imp (mapped P F Y) (Imp (post P n k E F b X Y) (target P (Succ n) k X Y b)))).
Definition at_length P k:=alls 6 (range P)
 (point (up_parameters 6 P) (up 6 k) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_length (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P k n E F b X Y : bounded (point P k n E F b X Y).
Proof. do 4 (apply bounded_imp;[unfold source,mapped,post;repeat first [apply ArithmeticReadbackSupportSyntax.environment_bounded|apply fact_bounded|constructor]|]);apply ArithmeticReadbackSupportSyntax.environment_bounded. Qed.
Lemma at_bounded P k : bounded (at_length P k).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P k n E F b X Y f : rename_formula f (point P k n E F b X Y)=point (rename_parameters f P) (rename_term f k) (rename_term f n) (rename_term f E) (rename_term f F) (rename_term f b) (rename_term f X) (rename_term f Y).
Proof. unfold point;cbn [rename_formula rename_term];rewrite source_rename,!mapped_rename,post_rename,target_rename;reflexivity. Qed.
Lemma at_rename P k f : rename_formula f (at_length P k)=at_length (rename_parameters f P) (rename_term f k).
Proof. unfold at_length;rewrite all_block_rename,point_rename,range_rename,up_parameters_rename,up_rename;reflexivity. Qed.
Lemma point_subst P k n E F b X Y f : subst_formula f (point P k n E F b X Y)=point (subst_parameters f P) (subst_term f k) (subst_term f n) (subst_term f E) (subst_term f F) (subst_term f b) (subst_term f X) (subst_term f Y).
Proof. unfold point;cbn [subst_formula subst_term];rewrite source_subst,!mapped_subst,post_subst,target_subst;reflexivity. Qed.
Lemma at_subst P k f : subst_formula f (at_length P k)=at_length (subst_parameters f P) (subst_term f k).
Proof. unfold at_length;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,range_subst,up_parameters_subst,lifted_up;reflexivity. Qed.
Lemma property_inst P k : inst k (property P)=at_length P k.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Definition use_at G P k n E F b X Y (HP:derives G (at_length P k))
 (HE:derives G (source P n k E F b)) (HX:derives G (mapped P E X))
 (HY:derives G (mapped P F Y)) (HO:derives G (post P n k E F b X Y)) :
 derives G (target P (Succ n) k X Y b).
Proof.
 pose (f:=fun i=>match i with 0=>Y|1=>X|2=>b|3=>F|4=>E|_=>n end).
 assert (HB:forall i,i<6->derives G (Le (f i) (range P))).
 { intros [|[|[|[|[|[|i]]]]]] Hi;try lia;unfold f,range.
 - eapply transitive;[exact (post_target_right G P n k E F b X Y HO)|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[exact (post_target_left G P n k E F b X Y HO)|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[exact (post_budget G P n k E F b X Y HO)|apply ArithmeticDigitBounds.extend_left].
 - eapply transitive;[exact (post_source_right G P n k E F b X Y HO)|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[exact (post_source_left G P n k E F b X Y HO)|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[apply forget_successor;exact (post_context G P n k E F b X Y HO)|apply ArithmeticAdditionCancellation.extend_right]. }
 pose proof (assigned 6 G (range P) _ f HB HP) as D;rewrite point_subst,parameters_assign,assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ D HE) HX) HY) HO).
Defined.
End ArithmeticReadbackSupportShiftSetup.
