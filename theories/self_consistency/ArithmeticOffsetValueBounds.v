(** Bound an accepted offset by its original scoped input. A larger observer
    need not expose its entire table bound as the value bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticPairEnvelope ArithmeticNaturalTotality
 ArithmeticOffsetShiftProgram ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftTotality
 ArithmeticOffsetShiftOutputSyntax ArithmeticOffsetShiftConstructionCarrier ArithmeticOffsetSubstitutionSetup
 ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetScopedFunctionality ArithmeticParallelPassBudget
 ArithmeticOffsetEnvironmentBounds ArithmeticEnvironmentShiftBounds ArithmeticContextInsertionBounds ArithmeticShiftEnvelopes
 ArithmeticExponentLaws ArithmeticCallEnvelope ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.
Module ArithmeticOffsetValueBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation lim:=ArithmeticOffsetShiftEnvelopes.limit.
Local Abbreviation env:=ArithmeticPairEnvelope.envelope.
Local Abbreviation expn:=ArithmeticOffsetShiftEnvelopes.exponent.
Local Abbreviation pr:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in getH T].
Definition monotone G B C (H:derives G (Le B C)):derives G (Le (lim B) (lim C)).
Proof. pose proof (ArithmeticParallelPassBudget.expression_monotone (lim (Var 0)) G (fun _=>B) (fun _=>C) (fun _=>H)) as M;
 rewrite !ArithmeticOffsetShiftEnvelopes.limit_subst in M;exact M. Defined.
Definition map_limit G B W:derives G (Le (lim B) (ArithmeticOffsetEnvironmentBounds.limit B W)).
Proof.
 unfold lim,ArithmeticOffsetShiftEnvelopes.limit,ArithmeticOffsetShiftEnvelopes.seed,
 ArithmeticOffsetEnvironmentBounds.limit,ArithmeticEnvironmentShiftBounds.limit,ArithmeticEnvironmentShiftBounds.seed,
 ArithmeticContextInsertionBounds.limit,ArithmeticContextInsertionBounds.exponent.
 apply ArithmeticExponentLaws.monotone,ArithmeticCallEnvelope.level_monotone,ArithmeticShiftEnvelopes.monotone.
 - do 2 apply successor_right;apply ArithmeticAdditionCancellation.extend_right.
 - apply successor_right,ArithmeticAdditionCancellation.extend_right.
Defined.
Definition frame B R P d n k t u:=And (model B R (Succ B))
 (And (ArithmeticOffsetSubstitutionSetup.conditions P)
 (And (Le B (ArithmeticOffsetSubstitutionSetup.source_bound P)) (And (Le d B) (And (Le k n)
 (And (fact R (Succ B) Scope [n;t]) (ArithmeticOffsetSubstitutionSyntax.offset P k d t u)))))).
Lemma frame_ren B R P d n k t u f:rename_formula f (frame B R P d n k t u)=
 frame (rename_term f B) (rename_term f R) (pr f P) (rename_term f d) (rename_term f n)
 (rename_term f k) (rename_term f t) (rename_term f u).
Proof. unfold frame;cbn [rename_formula];rewrite model_rename,ArithmeticOffsetSubstitutionSetup.conditions_rename,
 fact_rename,ArithmeticOffsetSubstitutionSyntax.offset_rename;reflexivity. Qed.
Definition observed G B R P d n k t u v (H:derives G (frame B R P d n k t u))
 (E:derives G (env (expn d n t) v)) (F:derives G (ArithmeticOffsetSubstitutionSyntax.offset P k d t v)):
 derives G (Le u (lim B)).
Proof.
 assert (M:derives G (ArithmeticOffsetSubstitutionSetup.conditions P)) by (getH H).
 assert (CB:derives G (Le B (ArithmeticOffsetSubstitutionSetup.source_bound P))) by (getH H).
 assert (SV:derives G (fact (ArithmeticOffsetSubstitutionSetup.source_table P)
 (Succ (ArithmeticOffsetSubstitutionSetup.source_bound P)) Scope [n;t])).
 { eapply ArithmeticModelCarrier.original_fact;[exact CB|getH H|exact (ArithmeticOffsetSubstitutionSetup.source_model _ _ M)|getH H]. }
 eapply left_equality;[apply symmetry;eapply (ArithmeticOffsetScopedFunctionality.unique _ P n k d t u v);
 [exact M|eapply transitive;[getH H|exact CB]|getH H|exact SV|getH H|exact F]|].
 eapply transitive;[exact (ArithmeticCallBounds.call_field G Shift [k;d;t;v] 3)|].
 eapply ArithmeticOffsetShiftConstructionCarrier.head_bound;
 [apply reflexive|getH H|getH H|getH H|exact E].
Defined.
Definition bound G B R P d n k t u (H:derives G (frame B R P d n k t u)):derives G (Le u (lim B)).
Proof.
 assert (M:derives G (ArithmeticOffsetSubstitutionSetup.conditions P)) by (getH H).
 pose proof (ArithmeticOffsetSubstitutionSetup.coherence_conditions _ _ M) as MC.
 assert (C:derives G (Le (lim B) (ArithmeticOffsetSubstitutionSetup.offset_bound P))).
 { eapply transitive;[apply monotone;getH H|exact (ArithmeticOffsetSubstitutionSetup.offset_capacity _ _ M)]. }
 pose proof (ArithmeticOffsetShiftTotality.shift_total G B R (ArithmeticOffsetSubstitutionSetup.offset_bound P)
 (ArithmeticOffsetSubstitutionSetup.offset_syntax P) (ArithmeticOffsetSubstitutionSetup.offset_table P) d n k t
 ltac:(getH H) (ArithmeticOffsetShiftCoherenceSetup.original_model _ _ MC)
 (ArithmeticOffsetShiftCoherenceSetup.offset_model _ _ MC) C ltac:(getH H) ltac:(getH H) ltac:(getH H)) as T.
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite frame_ren in PH.
 eapply ex_elim;[exact T|].
 unfold shift_formula;cbn [rename_formula];rewrite ArithmeticOffsetShiftEnvelopes.limit_rename.
 eapply (observed _ (shift_term B) (shift_term R) (pr Datatypes.S P) (shift_term d) (shift_term n)
 (shift_term k) (shift_term t) (shift_term u) (Var 0));
 [relax PH|eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here].
Defined.
End ArithmeticOffsetValueBounds.
Print Assumptions ArithmeticOffsetValueBounds.bound.
