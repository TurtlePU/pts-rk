(** The destination syntax and lexical graph codes have elementary bounds
    known before choosing them, so a history can store the same graphs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticFiniteSetActions ArithmeticCheckerFacts ArithmeticOriginalModelExistence ArithmeticSelectedStampProgram ArithmeticGuardedStampProgram ArithmeticRankedOccurrenceInduction ArithmeticSourceModelWitnesses ArithmeticStampCopyLexicalWorkspace ArithmeticOffsetShiftCoherenceSetup.
Module ArithmeticStampCopyGuardedAllocation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticStampCopyLexicalWorkspace.ArithmeticStampCopyLexicalWorkspace.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rn:=rename_term.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Local Abbreviation cd:=ArithmeticOffsetShiftCoherenceSetup.conditions.
Definition small V t:=Le t (cap(Succ V)).
Definition raw G W X (go:forall K f R,ext G K f->derives K (small (rn f W) R)->derives K (ArithmeticCheckerFacts.model (rn f W) R (Succ(rn f W)))->derives K (rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G W (Succ W))|];match goal with |-derives (?D::?J) _=>eapply (go (D::J) S (Var 0) (ArithmeticSourceModelWitnesses.under_binder G D));[exact (and_left (D::J) _ _ (here J D))|exact (and_right (D::J) _ _ (here J D))] end. Defined.
Definition select G W R V X (go:forall K f Q,ext G K f->derives K (small (rn f V) Q)->derives K (ArithmeticSelectedStampProgram.model (rn f V) (rn f R) (Succ(rn f W)) Q)->derives K (rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact (ArithmeticSelectedStampProgram.exists_model G V R (Succ W))|];match goal with |-derives (?D::?J) _=>eapply (go (D::J) S (Var 0) (ArithmeticSourceModelWitnesses.under_binder G D));[exact (and_left (D::J) _ _ (here J D))|exact (and_right (D::J) _ _ (here J D))] end. Defined.
Definition guard G V Q X (go:forall K f H,ext G K f->derives K (small (rn f V) H)->derives K (ArithmeticGuardedStampProgram.model (rn f V) (rn f Q) (Succ(rn f V)) H)->derives K (rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact (ArithmeticGuardedStampProgram.exists_model G V Q (Succ V))|];match goal with |-derives (?D::?J) _=>eapply (go (D::J) S (Var 0) (ArithmeticSourceModelWitnesses.under_binder G D));[exact (and_left (D::J) _ _ (here J D))|exact (and_right (D::J) _ _ (here J D))] end. Defined.
Definition paid V Q H:=And (small V Q) (small V H).
Lemma paid_ren V Q H f:rename_formula f (paid V Q H)=paid (rn f V) (rn f Q) (rn f H).
Proof. reflexivity. Qed.
Lemma small_ren V Q f:rename_formula f (small V Q)=small (rn f V) (rn f Q).
Proof. reflexivity. Qed.
Definition two G W R V X (go:forall K f Q H,ext G K f->derives K (paid (rn f V) Q H)->derives K (pair (rn f W) (rn f R) (rn f V) Q H)->derives K (rename_formula f X)):derives G X.
Proof.
 eapply (select G W R V X);intros K f Q v qb M;eapply (guard K (rn f V) Q);intros J h H w hb Hm;rewrite ArithmeticDomainSyntax.rename_formula_comp;eapply (go J _ (rn h Q) H (ArithmeticRankedOccurrenceInduction.compose G K J f h v w)).
 - pose proof (w _ qb) as q;rewrite small_ren,!rename_term_comp in q;rewrite !rename_term_comp in hb;apply and_intro;assumption.
 - pose proof (w _ M) as m;rewrite ArithmeticSelectedStampProgram.model_rename in m;cbn [rename_term] in m;rewrite !rename_term_comp in m;rewrite !rename_term_comp in Hm;apply and_intro;assumption.
Qed.
Theorem supply G W V X (go:forall K f R O E Q H,ext G K f->
 derives K (small (rn f W) R)->derives K (paid (rn f V) Q H)->
 derives K (cd (config (rn f W) R O E))->derives K (pair (rn f W) R (rn f V) Q H)->derives K (rename_formula f X)):derives G X.
Proof.
 eapply (raw G W X);intros K f R v b A;eapply (offset_with_raw K (rn f W) R _ A);intros J h O E w C;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (two J (rn h (rn f W)) (rn h R) (rn h (rn f V)));intros L z Q H m dd D;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (m _ C) as c;rewrite cd_ren in c;repeat rewrite rename_term_comp in c;repeat rewrite rename_term_comp in D;repeat rewrite rename_term_comp in dd.
 pose proof (m _ (w _ b)) as rb;rewrite !small_ren,!rename_term_comp in rb.
 eapply (go L _ (rn (fun i=>z(h i)) R) (rn z O) (rn z E) Q H);[exact (ArithmeticRankedOccurrenceInduction.compose G J L _ z (ArithmeticRankedOccurrenceInduction.compose G K J f h v w) m)|exact rb|exact dd|exact c|exact D].
Qed.
End ArithmeticStampCopyGuardedAllocation.
Print Assumptions ArithmeticStampCopyGuardedAllocation.supply.
