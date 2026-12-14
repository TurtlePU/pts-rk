(** Actual replacement in the fixed envelope models. Uniform totality
    constructs the operation and output Scope; the affine theorem then
    derives its output code bound from the original input scopes. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRawEnvelopeCapacities ArithmeticInitialRawEnvelope ArithmeticEnvironmentCodeSyntax ArithmeticUniformRawReplacement ArithmeticUniformRawTransfer ArithmeticRawReplacementProgram ArithmeticReplacementCodeBudget ArithmeticReplacementCodeSyntax ArithmeticNumericEnvelopes ArithmeticExponentLaws ArithmeticEnvironmentNodesSetup ArithmeticScopedEnvironmentList ArithmeticReplacementCodeSetup.
Module ArithmeticRawEnvelopeOperations.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticRawEnvelopeCapacities.ArithmeticRawEnvelopeCapacities.

Definition totality_capacity G K L C : derives G (Le (ArithmeticUniformRawReplacement.size (input_limit K L C)) (raw_limit K L C)).
Proof. apply extend_left. Defined.
Definition raw_syntax G B K L C : derives G (Le (raw_limit K L C) (syntax_limit B K L C)).
Proof. eapply transitive;[exact (call_field G Scope [raw_limit K L C;raw_limit K L C] 0)|apply extend_right]. Defined.
Definition input_code G K L C x (H:derives G (Le x (Exp C))) : derives G (Le x (input_limit K L C)).
Proof. eapply transitive;[exact H|apply extend_right]. Defined.
Definition input_context G K L C n (H:derives G (Le n K)) : derives G (Le n (input_limit K L C)).
Proof. eapply transitive;[exact H|eapply transitive;[apply extend_right|apply extend_left]]. Defined.
Definition input_length G K L C l (H:derives G (Le l L)) : derives G (Le l (input_limit K L C)).
Proof. eapply transitive;[exact H|eapply transitive;apply extend_left]. Defined.
Definition total G B K L C R T U H A Q n l E t
 (HM:derives G (models B K L C R T U H A Q))
 (HE:derives G (ArithmeticEnvironmentCodeSyntax.scoped (instance B K L C R T H A) n l E))
 (HT:derives G (fact R (Succ (syntax_limit B K L C)) Scope [l;t]))
 (BN:derives G (Le n K)) (BL:derives G (Le l L))
 (BE:derives G (Le E (Exp C))) (BT:derives G (Le t (Exp C))) : derives G
 (ArithmeticUniformRawTransfer.certificate (syntax_limit B K L C) R (raw_limit K L C) U n E t).
Proof.
 eapply (ArithmeticUniformRawTransfer.total _ (syntax_limit B K L C) R (raw_limit K L C) T (input_limit K L C)).
 - apply and_intro;[exact (syntax_model G B K L C R T U H A Q HM)|].
   apply and_intro;[exact (environment_model G B K L C R T U H A Q HM)|].
   apply and_intro;[exact HE|].
   apply and_intro;[exact HT|].
   apply and_intro;[apply input_context;exact BN|].
   apply and_intro;[apply input_length;exact BL|].
   apply and_intro;apply input_code;assumption.
 - exact (syntax_model G B K L C R T U H A Q HM).
 - exact (raw_model G B K L C R T U H A Q HM).
 - eapply transitive;[apply totality_capacity|apply raw_syntax].
 - apply totality_capacity.
Defined.
Definition certificate B K L C R U n E t:=BEx (Exp C)
 (And (ArithmeticRawReplacementProgram.fact (shift_term U) (Succ (raw_limit (shift_term K) (shift_term L) (shift_term C))) ArithmeticRawReplacementProgram.Replace [shift_term n;shift_term E;shift_term t;Var 0])
 (fact (shift_term R) (Succ (syntax_limit (shift_term B) (shift_term K) (shift_term L) (shift_term C))) Scope [shift_term n;Var 0])).
Lemma certificate_rename B K L C R U n E t f : rename_formula f (certificate B K L C R U n E t)=certificate
 (rename_term f B) (rename_term f K) (rename_term f L) (rename_term f C) (rename_term f R) (rename_term f U) (rename_term f n) (rename_term f E) (rename_term f t).
Proof. unfold certificate,BEx;cbn [rename_formula rename_term];rewrite ArithmeticRawReplacementProgram.fact_rename,fact_rename,!rename_shift;cbn [map rename_term lift_rename];rewrite raw_limit_rename,syntax_limit_rename,!rename_shift;reflexivity. Qed.
Definition introduce G B K L C R U n E t u
 (HU:derives G (Le u (Exp C)))
 (HF:derives G (ArithmeticRawReplacementProgram.fact U (Succ (raw_limit K L C)) ArithmeticRawReplacementProgram.Replace [n;E;t;u]))
 (HS:derives G (fact R (Succ (syntax_limit B K L C)) Scope [n;u])) : derives G (certificate B K L C R U n E t).
Proof.
 apply (ex_intro _ _ u);cbn [inst subst_formula subst_term replace_zero].
 rewrite ArithmeticRawReplacementProgram.fact_subst,fact_subst,!instantiate_shift_term;cbn [map subst_term replace_zero];rewrite raw_limit_subst,syntax_limit_subst,!instantiate_shift_term.
 apply and_intro;[exact HU|apply and_intro;assumption].
Defined.
Definition initial_code G B K L C (HC:derives G (Le (ArithmeticInitialRawEnvelope.initial_exponent B K L) C)) : derives G (Le B (Exp C)).
Proof.
 eapply transitive;[|apply ArithmeticExponentLaws.monotone;eapply ArithmeticReplacementCodeBudget.input_reserve;exact HC].
 eapply transitive;[apply extend_right|apply ArithmeticNumericEnvelopes.value_envelope].
Defined.
Definition bounded_total G B K L C R T U H A Q n l E t
 (HM:derives G (models B K L C R T U H A Q))
 (HE:derives G (ArithmeticEnvironmentCodeSyntax.scoped (instance B K L C R T H A) n l E))
 (HT:derives G (fact R (Succ (syntax_limit B K L C)) Scope [l;t]))
 (BE:derives G (Le E B)) (BT:derives G (Le t B))
 (NK:derives G (Le (Add n B) K)) (LL:derives G (Le (Add l B) L))
 (EC:derives G (Le (ArithmeticInitialRawEnvelope.initial_exponent B K L) C)) : derives G (certificate B K L C R U n E t).
Proof.
 assert (BN:derives G (Le n K)) by (eapply transitive;[apply extend_right|exact NK]).
 assert (BL:derives G (Le l L)) by (eapply transitive;[apply extend_right|exact LL]).
 assert (HC:derives G (Le B (Exp C))) by (exact (initial_code G B K L C EC)).
 pose proof (total G B K L C R T U H A Q n l E t HM HE HT BN BL (transitive _ _ _ _ BE HC) (transitive _ _ _ _ BT HC)) as HX0.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename in PM.
 pose proof (renaming _ _ Datatypes.S HE) as PE;rewrite ArithmeticEnvironmentCodeSyntax.scoped_rename,instance_rename in PE.
 pose proof (renaming _ _ Datatypes.S HT) as PT;rewrite fact_rename in PT;cbn [map rename_term] in PT;rewrite syntax_limit_rename in PT.
 pose proof (renaming _ _ Datatypes.S BE) as PBE;cbn [rename_formula] in PBE.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;cbn [rename_formula] in PBT.
 pose proof (renaming _ _ Datatypes.S NK) as PNK;cbn [rename_formula rename_term] in PNK.
 pose proof (renaming _ _ Datatypes.S LL) as PLL;cbn [rename_formula rename_term] in PLL.
 pose proof (renaming _ _ Datatypes.S EC) as PEC;cbn [rename_formula] in PEC;rewrite ArithmeticInitialRawEnvelope.initial_exponent_rename in PEC.
 eapply ex_elim;[exact HX0|].
 unfold shift_formula;rewrite certificate_rename.
 match goal with |-derives (?F::?G) _=>
 pose proof (and_left _ _ _ (and_right _ _ _ (here G F))) as HF;
 pose proof (and_right _ _ _ (and_right _ _ _ (here G F))) as HS end.
 match type of HF with derives ?G _=>
 pose proof (eq_rect _ (fun V=>derives G (ArithmeticRawReplacementProgram.fact (shift_term U) (Succ V) ArithmeticRawReplacementProgram.Replace [shift_term n;shift_term E;shift_term t;Var 0])) HF _ (raw_limit_rename K L C Datatypes.S)) as PF;
 pose proof (eq_rect _ (fun W=>derives G (fact (shift_term R) (Succ W) Scope [shift_term n;Var 0])) HS _ (syntax_limit_rename B K L C Datatypes.S)) as PS end.
 eapply introduce;[|exact PF|exact PS].
 eapply ArithmeticInitialRawEnvelope.bound;[relax PM|relax PE|relax PT|exact PF|relax PBE|relax PBT|relax PNK|relax PLL|relax PEC].
Defined.
End ArithmeticRawEnvelopeOperations.
Print Assumptions ArithmeticRawEnvelopeOperations.total.
Print Assumptions ArithmeticRawEnvelopeOperations.bounded_total.
