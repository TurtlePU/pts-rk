(** Raw replacement is constructed before the joint readback reserves.
    Input Scope is recovered from the actual readback in a local model. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryCarrier
 ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticOriginalModelExistence
 ArithmeticReadbackFunctionSyntax ArithmeticReadbackScopeSyntax ArithmeticReadbackScopes
 ArithmeticEnvironmentScopeRecovery ArithmeticUniformRawReplacement.
Module ArithmeticRawReadbackInput.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax.
Definition data V Y:=Add V Y.
Definition original B V Y:=Add B (invoke Scope [data V Y;data V Y]).
Definition input B V Y R T H normal n k E t c N:=And (model B R (Succ B))
 (And (ArithmeticNormalizedFacts.model V R (Succ B) T (Succ V))
 (And (ArithmeticHereditaryFacts.model Y R (Succ B) H (Succ Y))
 (And (ArithmeticHereditaryFacts.fact H (Succ Y) ArithmeticHereditaryProgram.EnvScope [n;k;E])
 (ArithmeticNormalizedFacts.fact T (Succ V) (ArithmeticReadbackFunctionSyntax.op normal) [k;t;c;N])))).
Definition result V Y n k E t:=ArithmeticUniformRawReplacement.package (data V Y) n k E t.
Lemma data_rename V Y rho : rename_term rho (data V Y)=data (rename_term rho V) (rename_term rho Y).
Proof. reflexivity. Qed.
Lemma original_rename B V Y rho : rename_term rho (original B V Y)=original (rename_term rho B) (rename_term rho V) (rename_term rho Y).
Proof. unfold original;cbn [rename_term];rewrite invoke_rename;reflexivity. Qed.
Lemma input_rename B V Y R T H normal n k E t c N rho : rename_formula rho (input B V Y R T H normal n k E t c N)=input (rename_term rho B) (rename_term rho V) (rename_term rho Y) (rename_term rho R) (rename_term rho T) (rename_term rho H) normal (rename_term rho n) (rename_term rho k) (rename_term rho E) (rename_term rho t) (rename_term rho c) (rename_term rho N).
Proof. unfold input;cbn [rename_formula];rewrite model_rename,ArithmeticNormalizedFacts.model_rename,ArithmeticHereditaryFacts.model_rename,ArithmeticHereditaryFacts.fact_rename,ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma result_rename V Y n k E t rho : rename_formula rho (result V Y n k E t)=result (rename_term rho V) (rename_term rho Y) (rename_term rho n) (rename_term rho k) (rename_term rho E) (rename_term rho t).
Proof. unfold result;rewrite ArithmeticUniformRawReplacement.package_rename,data_rename;reflexivity. Qed.
Definition from_models G B V Y R T H normal n k E t c N S J
 (HI:derives G (input B V Y R T H normal n k E t c N))
 (MS:derives G (model (original B V Y) S (Succ (original B V Y))))
 (MJ:derives G (ArithmeticHereditaryFacts.model Y S (Succ (original B V Y)) J (Succ Y))) :
 derives G (result V Y n k E t).
Proof.
 pose proof (and_left _ _ _ HI) as MR.
 pose proof (and_left _ _ _ (and_right _ _ _ HI)) as MT.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HI))) as MH.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HI)))) as HE.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HI)))) as HR.
 assert (BO:derives G (Le B (original B V Y))) by apply ArithmeticAdditionCancellation.extend_right.
 assert (BN:derives G (Le n (data V Y))).
 { eapply transitive;[apply reflects;exact (field_bound G H (Succ Y) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;k;E] 0 HE)|apply ArithmeticDigitBounds.extend_left]. }
 assert (BK:derives G (Le k (data V Y))).
 { eapply transitive;[apply reflects;exact (field_bound G H (Succ Y) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;k;E] 1 HE)|apply ArithmeticDigitBounds.extend_left]. }
 assert (BE:derives G (Le E (data V Y))).
 { eapply transitive;[apply reflects;exact (field_bound G H (Succ Y) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;k;E] 2 HE)|apply ArithmeticDigitBounds.extend_left]. }
 assert (BT:derives G (Le t (data V Y))).
 { eapply transitive;[apply reflects;exact (field_bound G T (Succ V) (ArithmeticNormalizedProgram.slot (ArithmeticReadbackFunctionSyntax.op normal)) [k;t;c;N] 1 HR)|apply ArithmeticAdditionCancellation.extend_right]. }
 assert (ST:derives G (fact S (Succ (original B V Y)) Scope [k;t])).
 { refine (ArithmeticReadbackScopes.endpoint_scope G
    (if normal then ArithmeticReadbackScopeSyntax.NormalRead else ArithmeticReadbackScopeSyntax.AtomicRead) false
    V B (original B V Y) R T S k t c N BO MR MS MT _ _).
   - destruct normal;exact HR.
   - eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
     apply pair_monotone;[apply reflexive|apply pair_monotone;[exact BK|apply pair_monotone;[exact BT|apply reflexive]]]. }
 apply (ArithmeticUniformRawReplacement.construct G (original B V Y) S Y J (data V Y) n k E t).
 apply and_intro;[exact MS|].
 apply and_intro;[exact MJ|].
 apply and_intro.
 - exact (ArithmeticHereditaryCarrier.two_model_fact G Y Y B (original B V Y) R S H J ArithmeticHereditaryProgram.EnvScope [n;k;E]
     (reflexive _ _) BO MR MS MH MJ HE).
 - apply and_intro;[exact ST|].
   apply and_intro;[exact BN|apply and_intro;[exact BK|apply and_intro;assumption]].
Defined.
Definition after_original G B V Y R T H normal n k E t c N S
 (HI:derives G (input B V Y R T H normal n k E t c N))
 (MS:derives G (model (original B V Y) S (Succ (original B V Y)))) :
 derives G (result V Y n k E t).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite input_rename in PI.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite model_rename in PS;cbn [rename_term] in PS;rewrite !original_rename in PS.
 eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G Y S (Succ (original B V Y)) (Succ Y))|].
 unfold shift_formula;rewrite result_rename.
 eapply from_models;[relax PI|relax PS|].
 rewrite <-original_rename;eapply and_right;apply here.
Defined.
Definition construct G B V Y R T H normal n k E t c N
 (HI:derives G (input B V Y R T H normal n k E t c N)) :
 derives G (result V Y n k E t).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite input_rename in PI.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (original B V Y) (Succ (original B V Y)))|].
 unfold shift_formula;rewrite result_rename.
 eapply after_original;[relax PI|].
 rewrite <-original_rename;eapply and_right;apply here.
Defined.
End ArithmeticRawReadbackInput.
Print Assumptions ArithmeticRawReadbackInput.construct.
