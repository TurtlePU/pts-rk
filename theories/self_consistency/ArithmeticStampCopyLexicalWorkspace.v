(** Allocate one coherent offset observer and the selected/guarded pair.
    All capacities are fixed before any model is chosen. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticCheckerFacts ArithmeticOriginalModelExistence ArithmeticInterchangeCarrier ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftProgram ArithmeticSelectedStampProgram ArithmeticGuardedStampProgram ArithmeticRankedOccurrenceInduction ArithmeticSourceModelWitnesses.
Module ArithmeticStampCopyLexicalWorkspace.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rn:=rename_term.
Local Abbreviation original:=ArithmeticCheckerFacts.model.
Local Abbreviation offset:=ArithmeticOffsetShiftProgram.model.
Local Abbreviation selected:=ArithmeticSelectedStampProgram.model.
Local Abbreviation guarded:=ArithmeticGuardedStampProgram.model.
Local Abbreviation cd:=ArithmeticOffsetShiftCoherenceSetup.conditions.
Local Abbreviation limit:=ArithmeticInterchangeCarrier.limit.
Definition config W R O C:=ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters W (limit W) R O C.
Definition pair W R V S H:=And (selected V R (Succ W) S) (guarded V S (Succ V) H).
Lemma pair_ren W R V S H f:rename_formula f (pair W R V S H)=pair (rn f W) (rn f R) (rn f V) (rn f S) (rn f H).
Proof. unfold pair;cbn [rename_formula];rewrite ArithmeticSelectedStampProgram.model_rename,ArithmeticGuardedStampProgram.model_rename;reflexivity. Qed.
Lemma cd_ren W R O C f:rename_formula f (cd (config W R O C))=cd (config (rn f W) (rn f R) (rn f O) (rn f C)).
Proof. rewrite ArithmeticOffsetShiftCoherenceSetup.conditions_rename;f_equal;change (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (rn f W) (rn f (limit W)) (rn f R) (rn f O) (rn f C)=config (rn f W) (rn f R) (rn f O) (rn f C));rewrite ArithmeticInterchangeCarrier.limit_rename;reflexivity. Qed.
Definition original_model G W X (go:forall K f R,ext G K f->derives K (original (rn f W) R (Succ(rn f W)))->derives K (rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G W (Succ W))|];match goal with |-derives (?D::?J) _=>exact (go (D::J) S (Var 0) (ArithmeticSourceModelWitnesses.under_binder G D) (and_right (D::J) _ _ (here J D))) end. Defined.
Definition offset_model G W R X (go:forall K f O,ext G K f->derives K (offset (rn f W) (rn f R) (Succ(rn f W)) O (Succ(rn f W)))->derives K (rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact (ArithmeticOffsetShiftProgram.exists_model G W R (Succ W) (Succ W))|];match goal with |-derives (?D::?J) _=>exact (go (D::J) S (Var 0) (ArithmeticSourceModelWitnesses.under_binder G D) (and_right (D::J) _ _ (here J D))) end. Defined.
Definition select_model G W R V X (go:forall K f Q,ext G K f->derives K (selected (rn f V) (rn f R) (Succ(rn f W)) Q)->derives K (rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact (ArithmeticSelectedStampProgram.exists_model G V R (Succ W))|];match goal with |-derives (?D::?J) _=>exact (go (D::J) S (Var 0) (ArithmeticSourceModelWitnesses.under_binder G D) (and_right (D::J) _ _ (here J D))) end. Defined.
Definition guard_model G V Q X (go:forall K f H,ext G K f->derives K (guarded (rn f V) (rn f Q) (Succ(rn f V)) H)->derives K (rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact (ArithmeticGuardedStampProgram.exists_model G V Q (Succ V))|];match goal with |-derives (?D::?J) _=>exact (go (D::J) S (Var 0) (ArithmeticSourceModelWitnesses.under_binder G D) (and_right (D::J) _ _ (here J D))) end. Defined.
Definition pair_of_models G W R V X (go:forall K f Q H,ext G K f->derives K (pair (rn f W) (rn f R) (rn f V) Q H)->derives K (rename_formula f X)):derives G X.
Proof.
 eapply (select_model G W R V X);intros K f Q v M;eapply (guard_model K (rn f V) Q);intros J h H w Hm;rewrite ArithmeticDomainSyntax.rename_formula_comp;eapply (go J _ (rn h Q) H (ArithmeticRankedOccurrenceInduction.compose G K J f h v w)).
 pose proof (w _ M) as m;rewrite ArithmeticSelectedStampProgram.model_rename in m;cbn [rename_term] in m;rewrite !rename_term_comp in m;rewrite !rename_term_comp in Hm;apply and_intro;assumption.
Qed.
Definition finish_offset G W R O X (A:derives G (original W R (Succ W))) (B:derives G (offset W R (Succ W) O (Succ W)))
 (go:forall K f E,ext G K f->derives K (cd (config (rn f W) (rn f R) (rn f O) E))->derives K (rename_formula f X)):derives G X.
Proof.
 eapply (original_model G (limit W) X);intros K f E v C;rewrite ArithmeticInterchangeCarrier.limit_rename in C;eapply (go K f E v).
 pose proof (v _ A) as a;rewrite ArithmeticCheckerFacts.model_rename in a;pose proof (v _ B) as b;rewrite ArithmeticOffsetShiftProgram.model_rename in b;apply and_intro;[exact a|apply and_intro;[exact b|apply and_intro;[exact C|apply reflexive]]].
Qed.
Definition offset_with_raw G W R X (A:derives G (original W R (Succ W)))
 (go:forall K f O E,ext G K f->derives K (cd (config (rn f W) (rn f R) O E))->derives K (rename_formula f X)):derives G X.
Proof.
 eapply (offset_model G W R X);intros K f O v M;pose proof (v _ A) as a;rewrite ArithmeticCheckerFacts.model_rename in a.
 eapply (finish_offset K (rn f W) (rn f R) O _ a M);intros J h E w C;rewrite ArithmeticDomainSyntax.rename_formula_comp,!rename_term_comp in *;eapply (go J _ (rn h O) E (ArithmeticRankedOccurrenceInduction.compose G K J f h v w));exact C.
Qed.
Theorem allocate G W V X (go:forall K f R O E Q H,ext G K f->derives K (cd (config (rn f W) R O E))->derives K (pair (rn f W) R (rn f V) Q H)->derives K (rename_formula f X)):derives G X.
Proof.
 eapply (original_model G W X);intros K f R v A;eapply (offset_with_raw K (rn f W) R _ A);intros J h O E w C;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (pair_of_models J (rn h (rn f W)) (rn h R) (rn h (rn f V)));intros L z Q H m D;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (m _ C) as c;rewrite cd_ren in c;repeat rewrite rename_term_comp in c;repeat rewrite rename_term_comp in D.
 eapply (go L _ (rn (fun i=>z(h i)) R) (rn z O) (rn z E) Q H);[exact (ArithmeticRankedOccurrenceInduction.compose G J L _ z (ArithmeticRankedOccurrenceInduction.compose G K J f h v w) m)|exact c|exact D].
Qed.
End ArithmeticStampCopyLexicalWorkspace.
Print Assumptions ArithmeticStampCopyLexicalWorkspace.allocate.
