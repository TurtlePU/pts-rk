(** Bounded construction and elimination of dependent sequences of the existing finite least models. Each model uses only preceding table variables; the construction retains every actual model certificate and table-code bound. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticFormulaSubstitution ArithmeticFiniteSetActions ArithmeticOriginalModelExistence ArithmeticNormalizedModelExistence ArithmeticNormalizedFacts ArithmeticOffsetShiftProgram ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticTermNodesProgram ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup ArithmeticRawSubstitutionModelSyntax.
Module ArithmeticModelTelescope.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .

Inductive request:=
| Original (bound:term)
| Normalized (bound external external_bound:term)
| Offset (bound external:term)
| Head (bound external external_bound:term)
| Standard (bound external external_bound:term)
| Nodes (bound:term).
Definition carrier q:=match q with Original B|Normalized B _ _|Offset B _|Head B _ _|Standard B _ _|Nodes B=>B end.
Definition storage q:=ArithmeticFiniteSetActions.capacity (Succ (carrier q)).
Definition certificate q table:=match q with
| Original B=>model B table (Succ B)
| Normalized B R C=>ArithmeticNormalizedFacts.model B R (Succ C) table (Succ B)
| Offset B R=>ArithmeticOffsetShiftProgram.model B R (Succ B) table (Succ B)
| Head B R C=>ArithmeticHeadPathProgram.model B R (Succ C) table
| Standard B R C=>ArithmeticStandardProgram.model B R (Succ C) table
| Nodes B=>ArithmeticTermNodesProgram.model B table end.
Definition map_request f q:=match q with
| Original B=>Original (f B)
| Normalized B R C=>Normalized (f B) (f R) (f C)
| Offset B R=>Offset (f B) (f R)
| Head B R C=>Head (f B) (f R) (f C)
| Standard B R C=>Standard (f B) (f R) (f C)
| Nodes B=>Nodes (f B) end.
Lemma storage_rename q f : rename_term f (storage q)=storage (map_request (rename_term f) q).
Proof. destruct q;reflexivity. Qed.
Lemma storage_subst q f : subst_term f (storage q)=storage (map_request (subst_term f) q).
Proof. destruct q;reflexivity. Qed.
Lemma map_request_compose q f g : map_request f (map_request g q)=map_request (fun t=>f (g t)) q.
Proof. destruct q;reflexivity. Qed.
Lemma certificate_rename q t f : rename_formula f (certificate q t)=certificate (map_request (rename_term f) q) (rename_term f t).
Proof. destruct q;cbn [certificate map_request];[apply model_rename|apply ArithmeticNormalizedFacts.model_rename|apply ArithmeticOffsetShiftProgram.model_rename|apply ArithmeticHeadPathProgram.model_rename|apply ArithmeticStandardProgram.model_rename|apply ArithmeticTermNodesProgram.model_rename]. Qed.
Lemma certificate_subst q t f : subst_formula f (certificate q t)=certificate (map_request (subst_term f) q) (subst_term f t).
Proof. destruct q;cbn [certificate map_request];[apply ArithmeticHornModelSubstitution.original_model_subst|apply ArithmeticNeutralTraceSetup.normalized_subst|apply ArithmeticOffsetShiftProgram.model_subst|apply ArithmeticHeadPathProgram.model_subst|apply ArithmeticStandardProgram.model_subst|apply ArithmeticTermNodesProgram.model_subst]. Qed.
Lemma certificate_bounded q t : bounded (certificate q t).
Proof. destruct q;cbn [certificate];[apply ArithmeticRawSubstitutionModelSyntax.original_bounded|apply ArithmeticNeutralTraceSetup.normalized_bounded|apply ArithmeticOffsetShiftProgram.model_bounded|apply ArithmeticHeadPathProgram.model_bounded|apply ArithmeticStandardProgram.model_bounded|apply ArithmeticTermNodesProgram.model_bounded]. Qed.
Definition exists_model G q : derives G (BEx (storage q) (certificate (map_request shift_term q) (Var 0))).
Proof.
 destruct q as [B|B R C|B R|B R C|B R C|B].
 - exact (ArithmeticOriginalModelExistence.exists_model G B (Succ B)).
 - exact (ArithmeticNormalizedModelExistence.exists_model G B R (Succ C) (Succ B)).
 - exact (ArithmeticOffsetShiftProgram.exists_model G B R (Succ B) (Succ B)).
 - exact (ArithmeticHeadPathProgram.exists_model G B R (Succ C)).
 - exact (ArithmeticStandardProgram.exists_model G B R (Succ C)).
 - exact (ArithmeticTermNodesProgram.exists_model G B).
Defined.
Definition with_tail G B A D (HA:derives G (BEx B A)) (HD:derives (map shift_formula G) D) : derives G (BEx B (And A D)).
Proof.
 eapply ex_elim;[exact HA|].
 apply (ex_intro _ _ (Var 0));match goal with |-derives ?C _=>change (derives C (inst (Var 0) (rename_formula (lift_rename Datatypes.S) (And (Le (Var 0) (shift_term B)) (And A D))))) end.
 rewrite ArithmeticFormulaSubstitution.instantiate_lift_shift.
 apply and_intro;[eapply and_left;apply here|apply and_intro;[eapply and_right;apply here|apply under;exact HD]].
Defined.
(** Each tail is written in the context extended by the preceding table.
    Existence never requires correctness of that table: least-model existence
    holds for every supplied external table. All certificates are retained. *)
Fixpoint telescope qs:=match qs with
| []=>Eq Zero Zero
| q::qs=>BEx (storage q) (And (certificate (map_request shift_term q) (Var 0)) (telescope qs)) end.
Lemma telescope_bounded qs : bounded (telescope qs).
Proof. induction qs;cbn [telescope];[constructor|apply bounded_ex,bounded_and;[apply certificate_bounded|exact IHqs]]. Qed.
Definition construct qs : forall G,derives G (telescope qs).
Proof. induction qs;intro G;cbn [telescope];[apply eq_reflexivity|apply with_tail;[apply exists_model|apply IHqs]]. Defined.
Definition frame q tail:=And (Le (Var 0) (shift_term (storage q)))
 (And (certificate (map_request shift_term q) (Var 0)) (telescope tail)).
Fixpoint context qs G:=match qs with []=>G|q::tail=>context tail (frame q tail::map shift_formula G) end.
Definition push qs : forall G A,derives G A->derives (context qs G) (raise (length qs) A).
Proof.
 induction qs as [|q qs IH];intros G A H;cbn [context length];[rewrite raise_zero;exact H|].
 rewrite <-raise_next;apply IH,under;exact (renaming _ _ Datatypes.S H).
Defined.
Fixpoint certificates qs:=match qs with
| []=>Eq Zero Zero
| q::tail=>And (raise (length tail) (And (Le (Var 0) (shift_term (storage q)))
 (certificate (map_request shift_term q) (Var 0)))) (certificates tail) end.
Lemma certificates_bounded qs : bounded (certificates qs).
Proof. induction qs;cbn [certificates];[constructor|apply bounded_and;[apply rename_bounded,bounded_and;[constructor|apply certificate_bounded]|exact IHqs]]. Qed.
Definition certify qs : forall G,derives (context qs G) (certificates qs).
Proof.
 induction qs as [|q qs IH];intro G;cbn [context certificates];[apply eq_reflexivity|].
 apply and_intro;[apply push, and_intro;[eapply and_left;apply here|eapply and_left;eapply and_right;apply here]|apply IH].
Defined.
Definition eliminate qs : forall G A,derives (context qs G) (raise (length qs) A)->derives G (telescope qs)->derives G A.
Proof.
 induction qs as [|q qs IH];intros G A H HT;cbn [context length telescope] in *.
 - rewrite raise_zero in H;exact H.
 - eapply ex_elim;[exact HT|].
   eapply IH;[|eapply and_right;eapply and_right;apply here].
   rewrite raise_next;exact H.
Defined.
Definition use_certificates G qs A
 (H:derives (certificates qs::context qs G) (raise (length qs) A)) : derives G A.
Proof. eapply eliminate;[|apply construct].
 exact (imp_elim _ _ _ (imp_intro _ _ _ H) (certify qs G)). Defined.

End ArithmeticModelTelescope.
