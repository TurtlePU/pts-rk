(** Recursive-use form of fixed-model totality. The source exponent and
    exact node count vary below one reserve. The produced certificate retains
    its precise affine envelope for the next call; no initial code bound or
    successful operation is a premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRawEnvelopeCapacities ArithmeticInitialRawEnvelope ArithmeticEnvironmentCodeSyntax ArithmeticUniformRawReplacement ArithmeticUniformRawTransfer ArithmeticRawReplacementProgram ArithmeticReplacementCodeBudget ArithmeticReplacementCodeSyntax ArithmeticNumericEnvelopes ArithmeticExponentLaws ArithmeticEnvironmentNodesSetup ArithmeticScopedEnvironmentList ArithmeticReplacementCodeSetup.
From PTSrk.SelfConsistency Require Import ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticRawEnvelopeOperations ArithmeticPairEnvelope ArithmeticReplacementCodeReserves ArithmeticReplacementCodeEnvelope.
Module ArithmeticReservedRawOperations.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticRawEnvelopeCapacities.ArithmeticRawEnvelopeCapacities.


Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.

Definition exponent B K L e s:=ArithmeticReplacementCodeBudget.budget
 (ArithmeticReplacementCodeBudget.lift_cost (Succ B) (Add K (Succ B)) L) e s.
Lemma exponent_rename B K L e s f : rename_term f (exponent B K L e s)=exponent (rename_term f B) (rename_term f K) (rename_term f L) (rename_term f e) (rename_term f s).
Proof. reflexivity. Qed.
Lemma exponent_subst B K L e s f : subst_term f (exponent B K L e s)=exponent (subst_term f B) (subst_term f K) (subst_term f L) (subst_term f e) (subst_term f s).
Proof. reflexivity. Qed.
Definition certificate B K L C R U n E t e s:=BEx (Exp C)
 (And (envelope (exponent (shift_term B) (shift_term K) (shift_term L) (shift_term e) (shift_term s)) (Var 0))
 (And (ArithmeticRawReplacementProgram.fact (shift_term U) (Succ (raw_limit (shift_term K) (shift_term L) (shift_term C))) ArithmeticRawReplacementProgram.Replace [shift_term n;shift_term E;shift_term t;Var 0])
 (fact (shift_term R) (Succ (syntax_limit (shift_term B) (shift_term K) (shift_term L) (shift_term C))) Scope [shift_term n;Var 0]))).
Lemma certificate_rename B K L C R U n E t e s f : rename_formula f (certificate B K L C R U n E t e s)=certificate
 (rename_term f B) (rename_term f K) (rename_term f L) (rename_term f C) (rename_term f R) (rename_term f U) (rename_term f n) (rename_term f E) (rename_term f t) (rename_term f e) (rename_term f s).
Proof. unfold certificate,BEx;cbn [rename_formula rename_term];rewrite envelope_rename,ArithmeticRawReplacementProgram.fact_rename,fact_rename,!rename_shift;cbn [map rename_term lift_rename];rewrite exponent_rename,raw_limit_rename,syntax_limit_rename,!rename_shift;reflexivity. Qed.
Definition introduce G B K L C R U n E t e s u
 (HR:derives G (Le (exponent B K L e s) C))
 (HU:derives G (envelope (exponent B K L e s) u))
 (HF:derives G (ArithmeticRawReplacementProgram.fact U (Succ (raw_limit K L C)) ArithmeticRawReplacementProgram.Replace [n;E;t;u]))
 (HS:derives G (fact R (Succ (syntax_limit B K L C)) Scope [n;u])) : derives G (certificate B K L C R U n E t e s).
Proof.
 apply (ex_intro _ _ u);cbn [inst subst_formula subst_term replace_zero].
 rewrite ArithmeticNaturalTotality.envelope_subst,ArithmeticRawReplacementProgram.fact_subst,fact_subst,!instantiate_shift_term;cbn [map subst_term replace_zero];rewrite exponent_subst,raw_limit_subst,syntax_limit_subst,!instantiate_shift_term.
 apply and_intro;[eapply ArithmeticReplacementCodeBudget.code_reserve;[exact HR|exact HU]|].
 apply and_intro;[exact HU|apply and_intro;assumption].
Defined.
Definition with_output G B K L C R T U H A Q n l E t e s u
 (HM:derives G (models B K L C R T U H A Q))
 (HE:derives G (ArithmeticEnvironmentCodeSyntax.scoped (instance B K L C R T H A) n l E))
 (HL:derives G (ArithmeticEnvironmentNodesSetup.listed (instance B K L C R T H A) E))
 (HN:derives G (ArithmeticReplacementCodeSyntax.count (instance B K L C R T H A) t s))
 (HR:derives G (ArithmeticReplacementCodeReserves.reserves (instance B K L C R T H A) K L C n l s e))
 (BE:derives G (envelope e E)) (BT:derives G (envelope e t))
 (HF:derives G (ArithmeticRawReplacementProgram.fact U (Succ (raw_limit K L C)) ArithmeticRawReplacementProgram.Replace [n;E;t;u]))
 (HS:derives G (fact R (Succ (syntax_limit B K L C)) Scope [n;u])) : derives G (certificate B K L C R U n E t e s).
Proof.
 eapply introduce;[exact (ArithmeticReplacementCodeReserves.source_budget G _ K L C n l s e HR)| |exact HF|exact HS].
 eapply (ArithmeticReplacementCodeEnvelope.bound G (instance B K L C R T H A) U K L C t n l E u s e);[exact (ready G B K L C R T U H A Q HM)|].
 apply and_intro;[exact HE|].
 apply and_intro;[exact HL|].
 apply and_intro;[exact HN|].
 apply and_intro;[exact HF|].
 apply and_intro;[exact HR|apply and_intro;assumption].
Defined.
Definition reserve_input G e C t (HC:derives G (Le e C)) (HT:derives G (envelope e t)) : derives G (Le t (Exp C)).
Proof. eapply transitive;[apply extend_right|eapply enlarge;[exact HC|exact HT]]. Defined.
Definition total G B K L C R T U H A Q n l E t e s
 (HM:derives G (models B K L C R T U H A Q))
 (HE:derives G (ArithmeticEnvironmentCodeSyntax.scoped (instance B K L C R T H A) n l E))
 (HT:derives G (fact R (Succ (syntax_limit B K L C)) Scope [l;t]))
 (HL:derives G (ArithmeticEnvironmentNodesSetup.listed (instance B K L C R T H A) E))
 (HN:derives G (ArithmeticReplacementCodeSyntax.count (instance B K L C R T H A) t s))
 (HR:derives G (ArithmeticReplacementCodeReserves.reserves (instance B K L C R T H A) K L C n l s e))
 (BE:derives G (envelope e E)) (BT:derives G (envelope e t)) : derives G (certificate B K L C R U n E t e s).
Proof.
 pose proof (ArithmeticReplacementCodeReserves.context_bound G _ K L C n l s e HR) as BN.
 pose proof (ArithmeticReplacementCodeReserves.length_bound G _ K L C n l s e HR) as BL.
 pose proof (ArithmeticReplacementCodeReserves.exponent_bound G _ K L C n l s e HR) as BC.
 pose proof (ArithmeticRawEnvelopeOperations.total G B K L C R T U H A Q n l E t HM HE HT BN BL
 (reserve_input G e C E BC BE) (reserve_input G e C t BC BT)) as HX0.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename in PM.
 pose proof (renaming _ _ Datatypes.S HE) as PE;rewrite ArithmeticEnvironmentCodeSyntax.scoped_rename,instance_rename in PE.
 pose proof (renaming _ _ Datatypes.S HL) as PL;rewrite ArithmeticEnvironmentNodesSetup.listed_rename,instance_rename in PL.
 pose proof (renaming _ _ Datatypes.S HN) as PN;rewrite ArithmeticReplacementCodeSyntax.count_rename,instance_rename in PN.
 pose proof (renaming _ _ Datatypes.S HR) as PR;rewrite ArithmeticReplacementCodeReserves.reserves_rename,instance_rename in PR.
 pose proof (renaming _ _ Datatypes.S BE) as PBE;rewrite envelope_rename in PBE.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;rewrite envelope_rename in PBT.
 eapply ex_elim;[exact HX0|];unfold shift_formula;rewrite certificate_rename.
 match goal with |-derives (?F::?G) _=>
 pose proof (and_left _ _ _ (and_right _ _ _ (here G F))) as HF;
 pose proof (and_right _ _ _ (and_right _ _ _ (here G F))) as HS end.
 match type of HF with derives ?G _=>
 pose proof (eq_rect _ (fun V=>derives G (ArithmeticRawReplacementProgram.fact (shift_term U) (Succ V) ArithmeticRawReplacementProgram.Replace [shift_term n;shift_term E;shift_term t;Var 0])) HF _ (raw_limit_rename K L C Datatypes.S)) as PF;
 pose proof (eq_rect _ (fun W=>derives G (fact (shift_term R) (Succ W) Scope [shift_term n;Var 0])) HS _ (syntax_limit_rename B K L C Datatypes.S)) as PS end.
 eapply with_output;[relax PM|relax PE|relax PL|relax PN|relax PR|relax PBE|relax PBT|exact PF|exact PS].
Defined.
End ArithmeticReservedRawOperations.
Print Assumptions ArithmeticReservedRawOperations.total.
