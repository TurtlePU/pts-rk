(** Replay initial and subsequent substitutions in a common pair of
    observers, including when the first real beta used different raw and
    decoration tables. Both new carriers are allocated arithmetically. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticOriginalModelExistence ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticPositiveMonotonicity ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStampCopyProgram ArithmeticOccurrenceCopyDescent ArithmeticRankedOccurrenceInduction ArithmeticDomainSyntax ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticOccurrenceCopyCarrier.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rn:=rename_term.
Local Abbreviation models:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation cm:=ArithmeticStampCopyProgram.model.
Definition includes (p q:fs):=And (models p)(And (models q)(And (Le (p 0)(q 0))(Le (p 2)(q 2)))).
Lemma includes_ren p q f:rename_formula f (includes p q)=includes (ren f p)(ren f q).
Proof. unfold includes;cbn [rename_formula];rewrite !ArithmeticOccurrenceCopyDescent.models_ren;reflexivity. Qed.
Theorem transfer G p q k x z t l u a (I:derives G (includes p q))(O:derives G (move p k x z t l u a)):derives G (move q k x z t l u a).
Proof.
 pose proof (and_left _ _ _ I) as mp;pose proof (and_left _ _ _ (and_right _ _ _ I)) as mq;pose proof (and_right _ _ _ (and_right _ _ _ I)) as bounds;pose proof (and_left _ _ _ mp) as rp;pose proof (and_left _ _ _ mq) as rq;pose proof (and_left _ _ _ bounds) as U;pose proof (and_right _ _ _ bounds) as V;pose proof (and_right _ _ _ O) as C.
 apply and_intro;[exact (ArithmeticModelCarrier.original_fact G (p 0)(q 0)(p 1)(q 1) _ _ U rp rq (and_left _ _ _ O))|].
 apply and_intro;[eapply transitive;[eapply and_left;exact C|apply ArithmeticSuccessorDeductions.successor_monotone;exact V]|].
 eapply ArithmeticPositiveMonotonicity.use_included;[eapply (ArithmeticRelativeModelCarrier.included_models G ArithmeticStampCopyProgram.program (p 2)(q 2)(p 1)(Succ(p 0))(q 1)(Succ(q 0)));[exact V|apply ArithmeticSuccessorDeductions.successor_monotone;exact U|exact (ArithmeticModelCarrier.original_included _ _ _ _ _ U rp rq)|eapply and_right;exact mp|eapply and_right;exact mq]|eapply and_left;exact C|eapply and_right;exact C].
Qed.
Definition fields (W R V C:term) (i:nat):=match i with 0=>W|1=>R|2=>V|_=>C end.
Definition widen G p q X (M:derives G (models p))(N:derives G (models q))
 (go:forall K f R C,ext G K f->let t:=fields (rn f(Add (p 0)(q 0))) R (rn f(Add (p 2)(q 2))) C in derives K (includes (ren f p) t)->derives K (includes (ren f q) t)->derives K (rename_formula f X)):derives G X.
Proof.
 pose (W:=Add (p 0)(q 0));pose (V:=Add (p 2)(q 2));eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G W (Succ W))|].
 match goal with |-derives (?A::?J) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G A);pose proof (and_right _ _ _ (here J A)) as raw0 end.
 eapply ex_elim;[exact (ArithmeticStampCopyProgram.exists_model _ (shift_term V)(Var 0)(Succ(shift_term W)))|].
 match goal with |-derives (?A::List.map shift_formula ?K) _=>pose (mv:=ArithmeticSourceModelWitnesses.under_binder K A);pose proof (and_right _ _ _ (here (List.map shift_formula K) A)) as cp;pose proof (mv _ raw0) as raw1 end.
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp;pose (g:=fun i=>S(S i));pose (v:=ArithmeticRankedOccurrenceInduction.compose _ _ _ S S m mv).
 pose proof (v _ M) as mm;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mm;pose proof (v _ N) as nn;rewrite ArithmeticOccurrenceCopyDescent.models_ren in nn;rewrite ArithmeticCheckerFacts.model_rename in raw1.
 eapply (go _ g (Var 1)(Var 0) v);apply and_intro;[exact mm|apply and_intro|exact nn|apply and_intro].
 - apply and_intro;[replace (rn g (Add (p 0)(q 0))) with (rn S (shift_term W));[exact raw1|unfold shift_term;rewrite rename_term_comp;reflexivity]|replace (rn g (Add (p 0)(q 0))) with (rn S (shift_term W)) by (unfold shift_term;rewrite rename_term_comp;reflexivity);replace (rn g (Add (p 2)(q 2))) with (rn S (shift_term V)) by (unfold shift_term;rewrite rename_term_comp;reflexivity);exact cp].
 - apply and_intro;apply ArithmeticAdditionCancellation.extend_right.
 - apply and_intro;[replace (rn g (Add (p 0)(q 0))) with (rn S (shift_term W));[exact raw1|unfold shift_term;rewrite rename_term_comp;reflexivity]|replace (rn g (Add (p 0)(q 0))) with (rn S (shift_term W)) by (unfold shift_term;rewrite rename_term_comp;reflexivity);replace (rn g (Add (p 2)(q 2))) with (rn S (shift_term V)) by (unfold shift_term;rewrite rename_term_comp;reflexivity);exact cp].
 - apply and_intro;apply ArithmeticDigitBounds.extend_left.
Qed.
End ArithmeticOccurrenceCopyCarrier.
Print Assumptions ArithmeticOccurrenceCopyCarrier.transfer.
Print Assumptions ArithmeticOccurrenceCopyCarrier.widen.
