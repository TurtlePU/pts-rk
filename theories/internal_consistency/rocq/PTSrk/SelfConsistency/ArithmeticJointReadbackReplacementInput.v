(** Data-only capacities and literal premises for uniform replacement
    readback. The small source worker carrier remains independent. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryCarrier
 ArithmeticRelativeModelCarrier ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds
 ArithmeticEnvironmentReadbackProgram ArithmeticEnvironmentReadbackCarrier ArithmeticReadbackFunctionSyntax
 ArithmeticUniformRawReplacement ArithmeticRawReadbackInput ArithmeticJointReadbackSetup ArithmeticJointReadbackData
 ArithmeticJointReadbackResources ArithmeticJointReadbackInitialSetup ArithmeticJointReadbackInputTransfer
 ArithmeticJointReadbackInitialReplacement ArithmeticJointReadbackInitialApplication ArithmeticJointReadbackReplacementPackage.
Module ArithmeticJointReadbackReplacementInput.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticJointReadbackSetup.ArithmeticJointReadbackSetup ArithmeticJointReadbackResources.ArithmeticJointReadbackResources.
Definition output_bound V Y:=ArithmeticUniformRawReplacement.size (Add V Y).
Definition base B V Y:=Add B (output_bound V Y).
Definition seed V Y D:=Add (Add (Add V Y) D) (output_bound V Y).
Lemma output_bound_rename V Y rho : rename_term rho (output_bound V Y)=output_bound (rename_term rho V) (rename_term rho Y).
Proof. unfold output_bound;rewrite ArithmeticUniformRawReplacement.size_rename;reflexivity. Qed.
Lemma output_bound_subst V Y rho : subst_term rho (output_bound V Y)=output_bound (subst_term rho V) (subst_term rho Y).
Proof. unfold output_bound;rewrite ArithmeticUniformRawReplacement.size_subst;reflexivity. Qed.
Lemma base_rename B V Y rho : rename_term rho (base B V Y)=base (rename_term rho B) (rename_term rho V) (rename_term rho Y).
Proof. unfold base;cbn [rename_term];rewrite output_bound_rename;reflexivity. Qed.
Lemma base_subst B V Y rho : subst_term rho (base B V Y)=base (subst_term rho B) (subst_term rho V) (subst_term rho Y).
Proof. unfold base;cbn [subst_term];rewrite output_bound_subst;reflexivity. Qed.
Lemma seed_rename V Y D rho : rename_term rho (seed V Y D)=seed (rename_term rho V) (rename_term rho Y) (rename_term rho D).
Proof. unfold seed;cbn [rename_term];rewrite output_bound_rename;reflexivity. Qed.
Lemma seed_subst V Y D rho : subst_term rho (seed V Y D)=seed (subst_term rho V) (subst_term rho Y) (subst_term rho D).
Proof. unfold seed;cbn [subst_term];rewrite output_bound_subst;reflexivity. Qed.
Definition settings B V M Y D H R T S J Z O N L:=ArithmeticJointReadbackInitialSetup.parameters (base B V Y) V M (seed V Y D) H R T S J Z O N L.
Definition models B V M Y D H R T S J Z O N L:=ArithmeticJointReadbackInitialSetup.models (base B V Y) V M (seed V Y D) R H T S J Z O N L.
Definition certificate B V M Y D H R T S J Z O N L n E t v:=ArithmeticJointReadbackReplacementPackage.certificate (base B V Y) V M (seed V Y D) H R T S J Z O N L n E t v (output_bound V Y).
Lemma settings_rename B V M Y D H R T S J Z O N L rho : rename_parameters rho (settings B V M Y D H R T S J Z O N L)=settings (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Y) (rename_term rho D) (rename_term rho H) (rename_term rho R) (rename_term rho T) (rename_term rho S) (rename_term rho J) (rename_term rho Z) (rename_term rho O) (rename_term rho N) (rename_term rho L).
Proof. unfold settings;rewrite ArithmeticJointReadbackInitialSetup.parameters_rename,!base_rename,!seed_rename;reflexivity. Qed.
Lemma models_rename B V M Y D H R T S J Z O N L rho : rename_formula rho (models B V M Y D H R T S J Z O N L)=models (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Y) (rename_term rho D) (rename_term rho H) (rename_term rho R) (rename_term rho T) (rename_term rho S) (rename_term rho J) (rename_term rho Z) (rename_term rho O) (rename_term rho N) (rename_term rho L).
Proof. unfold models;rewrite ArithmeticJointReadbackInitialSetup.models_rename,!base_rename,!seed_rename;reflexivity. Qed.
Lemma certificate_rename B V M Y D H R T S J Z O N L n E t v rho : rename_formula rho (certificate B V M Y D H R T S J Z O N L n E t v)=certificate (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Y) (rename_term rho D) (rename_term rho H) (rename_term rho R) (rename_term rho T) (rename_term rho S) (rename_term rho J) (rename_term rho Z) (rename_term rho O) (rename_term rho N) (rename_term rho L) (rename_term rho n) (rename_term rho E) (rename_term rho t) (rename_term rho v).
Proof. unfold certificate;rewrite ArithmeticJointReadbackReplacementPackage.certificate_rename,!base_rename,!seed_rename,!output_bound_rename;reflexivity. Qed.
Lemma normal_bound_rename B V M Y D H R T S J Z O N L rho : rename_term rho (normal_bound (settings B V M Y D H R T S J Z O N L))=normal_bound (settings (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Y) (rename_term rho D) (rename_term rho H) (rename_term rho R) (rename_term rho T) (rename_term rho S) (rename_term rho J) (rename_term rho Z) (rename_term rho O) (rename_term rho N) (rename_term rho L)).
Proof. exact (f_equal normal_bound (settings_rename B V M Y D H R T S J Z O N L rho)). Qed.
Lemma syntax_bound_rename B V M Y D H R T S J Z O N L rho : rename_term rho (syntax_bound (settings B V M Y D H R T S J Z O N L))=syntax_bound (settings (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Y) (rename_term rho D) (rename_term rho H) (rename_term rho R) (rename_term rho T) (rename_term rho S) (rename_term rho J) (rename_term rho Z) (rename_term rho O) (rename_term rho N) (rename_term rho L)).
Proof. exact (f_equal syntax_bound (settings_rename B V M Y D H R T S J Z O N L rho)). Qed.
Lemma map_bound_rename B V M Y D H R T S J Z O N L rho : rename_term rho (map_bound (settings B V M Y D H R T S J Z O N L))=map_bound (settings (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Y) (rename_term rho D) (rename_term rho H) (rename_term rho R) (rename_term rho T) (rename_term rho S) (rename_term rho J) (rename_term rho Z) (rename_term rho O) (rename_term rho N) (rename_term rho L)).
Proof. exact (f_equal map_bound (settings_rename B V M Y D H R T S J Z O N L rho)). Qed.
Definition input B V M Y D R0 T0 S0 A0 I0 normal r n k E F t c Tn v d:=And
 (ArithmeticRawReadbackInput.input B V Y R0 T0 A0 normal n k E t c Tn)
 (And (ArithmeticHereditaryFacts.model M R0 (Succ B) S0 (Succ M))
 (And (ArithmeticEnvironmentReadbackProgram.model D T0 (Succ V) I0 (Succ D))
 (And (ArithmeticHereditaryFacts.fact A0 (Succ Y) ArithmeticHereditaryProgram.EnvScope [n;k;F])
 (And (ArithmeticHereditaryFacts.fact S0 (Succ M) ArithmeticHereditaryProgram.Replace [r;n;F;Tn;v])
 (ArithmeticEnvironmentReadbackProgram.fact I0 (Succ D) n E F d))))).
Lemma input_rename B V M Y D R0 T0 S0 A0 I0 normal r n k E F t c Tn v d rho : rename_formula rho (input B V M Y D R0 T0 S0 A0 I0 normal r n k E F t c Tn v d)=input (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Y) (rename_term rho D) (rename_term rho R0) (rename_term rho T0) (rename_term rho S0) (rename_term rho A0) (rename_term rho I0) normal (rename_term rho r) (rename_term rho n) (rename_term rho k) (rename_term rho E) (rename_term rho F) (rename_term rho t) (rename_term rho c) (rename_term rho Tn) (rename_term rho v) (rename_term rho d).
Proof. unfold input;cbn [rename_formula];rewrite ArithmeticRawReadbackInput.input_rename,ArithmeticHereditaryFacts.model_rename,ArithmeticEnvironmentReadbackProgram.model_rename,!ArithmeticHereditaryFacts.fact_rename,ArithmeticEnvironmentReadbackProgram.fact_rename;reflexivity. Qed.
Definition normal_seed G V Y D : derives G (Le V (seed V Y D)).
Proof. do 2 (eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right]);apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition environment_seed G V Y D : derives G (Le Y (seed V Y D)).
Proof. do 2 (eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right]);apply ArithmeticDigitBounds.extend_left. Defined.
Definition paired_seed G V Y D : derives G (Le D (seed V Y D)).
Proof. eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];apply ArithmeticDigitBounds.extend_left. Defined.
Definition output_seed G V Y D : derives G (Le (output_bound V Y) (seed V Y D)).
Proof. apply ArithmeticDigitBounds.extend_left. Defined.
Definition ready G B V M Y D H R T S J Z O N L (HM:derives G (models B V M Y D H R T S J Z O N L)) : derives G (conditions (settings B V M Y D H R T S J Z O N L)).
Proof. exact (ArithmeticJointReadbackInitialSetup.ready G _ _ _ _ _ _ _ _ _ _ _ _ _ HM). Defined.
Definition old_original_cover G B V M Y D H R T S J Z O N L : derives G (Le B (syntax_bound (settings B V M Y D H R T S J Z O N L))).
Proof. eapply transitive;[|apply ArithmeticJointReadbackInitialSetup.original_cover];apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition raw_original_cover G B V M Y D H R T S J Z O N L : derives G (Le (output_bound V Y) (syntax_bound (settings B V M Y D H R T S J Z O N L))).
Proof. eapply transitive;[|apply ArithmeticJointReadbackInitialSetup.original_cover];apply ArithmeticDigitBounds.extend_left. Defined.
Definition raw_map_cover G B V M Y D H R T S J Z O N L (HM:derives G (models B V M Y D H R T S J Z O N L)) : derives G (Le (output_bound V Y) (map_bound (settings B V M Y D H R T S J Z O N L))).
Proof. eapply transitive;[apply output_seed|exact (ArithmeticJointReadbackInputTransfer.map_cover G _ _ _ _ _ _ _ _ _ _ _ _ _ (ready G B V M Y D H R T S J Z O N L HM))]. Defined.
Definition environment_cover G B V M Y D H R T S J Z O N L (HM:derives G (models B V M Y D H R T S J Z O N L)) : derives G (Le Y (map_bound (settings B V M Y D H R T S J Z O N L))).
Proof. eapply transitive;[apply environment_seed|exact (ArithmeticJointReadbackInputTransfer.map_cover G _ _ _ _ _ _ _ _ _ _ _ _ _ (ready G B V M Y D H R T S J Z O N L HM))]. Defined.
Definition from_value G B V M Y D R0 T0 S0 A0 I0 normal r n k E F t c Tn v d H R T S J Z O N L I x
 (HI:derives G (input B V M Y D R0 T0 S0 A0 I0 normal r n k E F t c Tn v d))
 (HM:derives G (models B V M Y D H R T S J Z O N L))
 (MI:derives G (ArithmeticEnvironmentReadbackProgram.model D T (Succ (normal_bound (settings B V M Y D H R T S J Z O N L))) I (Succ D)))
 (BX:derives G (Le x (output_bound V Y)))
 (RX:derives G (ArithmeticJointReadbackData.raw (settings B V M Y D H R T S J Z O N L) n E t x))
 (SX:derives G (ArithmeticJointReadbackData.scope (settings B V M Y D H R T S J Z O N L) n x)) : derives G (certificate B V M Y D H R T S J Z O N L n E t v).
Proof.
 pose proof (and_left _ _ _ HI) as H0.
 pose proof (and_left _ _ _ H0) as MR.
 pose proof (and_left _ _ _ (and_right _ _ _ H0)) as MT.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H0))) as MA.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H0)))) as HE.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H0)))) as RR.
 pose proof (and_left _ _ _ (and_right _ _ _ HI)) as MS.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HI))) as MI0.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HI)))) as HF.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HI))))) as HS.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HI))))) as HP.
 pose proof (ready G B V M Y D H R T S J Z O N L HM) as HC.
 pose proof (old_original_cover G B V M Y D H R T S J Z O N L) as BO.
 pose proof (ArithmeticJointReadbackInitialSetup.normal_cover G (base B V Y) V M (seed V Y D) H R T S J Z O N L) as BV.
 pose proof (environment_cover G B V M Y D H R T S J Z O N L HM) as BY.
 unfold certificate;eapply ArithmeticJointReadbackReplacementPackage.certificate_intro;[exact BX|].
 apply and_intro;[exact RX|apply and_intro;[exact SX|]].
 eapply ArithmeticJointReadbackInitialReplacement.replace.
 - exact HC.
 - exact MI.
 - exact (ArithmeticEnvironmentReadbackCarrier.normal_models G D B _ V _ R0 R T0 T I0 I n E F d BO BV MR (original_model G _ HC) MT (normal_model G _ HC) MI0 MI HP).
 - exact (ArithmeticRelativeModelCarrier.two_model_fact G V _ B _ R0 R T0 T (ArithmeticReadbackFunctionSyntax.op normal) [k;t;c;Tn] BV BO MR (original_model G _ HC) MT (normal_model G _ HC) RR).
 - exact (ArithmeticHereditaryCarrier.two_model_fact G M M B _ R0 R S0 S ArithmeticHereditaryProgram.Replace [r;n;F;Tn;v] (reflexive _ _) BO MR (original_model G _ HC) MS (source_model G _ HC) HS).
 - exact (ArithmeticHereditaryCarrier.two_model_fact G Y _ B _ R0 R A0 Z ArithmeticHereditaryProgram.EnvScope [n;k;E] BY BO MR (original_model G _ HC) MA (environment_model G _ HC) HE).
 - exact (ArithmeticHereditaryCarrier.two_model_fact G Y _ B _ R0 R A0 Z ArithmeticHereditaryProgram.EnvScope [n;k;F] BY BO MR (original_model G _ HC) MA (environment_model G _ HC) HF).
 - exact RX.
 - exact SX.
 - eapply transitive;[apply reflects;exact (field_bound G T0 (Succ V) (ArithmeticNormalizedProgram.slot (ArithmeticReadbackFunctionSyntax.op normal)) [k;t;c;Tn] 2 RR)|apply normal_seed].
 - eapply transitive;[apply reflects;exact (field_bound G I0 (Succ D) (Context) [n;E;F;d] 3 HP)|apply paired_seed].
 - eapply transitive;[apply reflects;exact (field_bound G A0 (Succ Y) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;k;E] 0 HE)|apply environment_seed].
 - eapply transitive;[apply reflects;exact (field_bound G A0 (Succ Y) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;k;E] 1 HE)|apply environment_seed].
 - eapply transitive;[apply reflects;exact (field_bound G A0 (Succ Y) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;k;E] 2 HE)|apply environment_seed].
 - eapply transitive;[apply reflects;exact (field_bound G A0 (Succ Y) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;k;F] 2 HF)|apply environment_seed].
 - eapply transitive;[apply reflects;exact (field_bound G T0 (Succ V) (ArithmeticNormalizedProgram.slot (ArithmeticReadbackFunctionSyntax.op normal)) [k;t;c;Tn] 1 RR)|apply normal_seed].
 - eapply transitive;[exact BX|apply output_seed].
Defined.
End ArithmeticJointReadbackReplacementInput.
Print Assumptions ArithmeticJointReadbackReplacementInput.from_value.
