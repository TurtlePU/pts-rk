(** Recover the prescribed source grade on a particular copied decoration,
    including a stamp observed independently inside a larger contractum. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionResult
 ArithmeticStampCopyProgram ArithmeticStampCopyStorage ArithmeticStampCopyResult ArithmeticRankedGradeFunctionality ArithmeticStampCopyAgreementSyntax
 ArithmeticStampCopyAgreementRows ArithmeticStampCopyFunctionality ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticCopiedGradeRecovery.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation dst:=ArithmeticRankedSubstitutionFrame.dst.
Definition cells (p:fs) V Z W R (i:nat):=match i with 4=>p 37|5=>p 38|6=>p 13|7=>p 14|8=>V|9=>Z|10=>W|11=>R|12=>p 11|_=>p i end.
Theorem recover G p q V Z W R d n t l g h k m u a e N v w
 (S:derives G (model_at p))(O:derives G (entry p d n t l g h))(C:derives G (ArithmeticStampCopyAgreementRows.observers (cells p V Z W R)))
 (D:derives G (model_at (dst p)))(Q:derives G (model_at q))(F:derives G (ArithmeticStampCopyResult.output p k t l m u g h))
 (A:derives G (ArithmeticStampCopyProgram.copied Z V (p 11) k t l a))(B:derives G (entry q e N u a v w)):derives G (Eq g v).
Proof.
 eapply (ArithmeticStampCopyResult.open_output G p k t l m u g h);[exact F|];intros J f label flag mv data.
 pose proof (mv _ S) as sm;unfold model_at in sm;rewrite ArithmeticRankedRedexProgram.model_rename in sm.
 pose proof (mv _ O) as old;unfold entry in old;rewrite ArithmeticRankedRedexProgram.fact_rename in old.
 pose proof (mv _ C) as cm;rewrite ArithmeticStampCopyAgreementRows.observers_ren in cm.
 pose proof (mv _ A) as actual;rewrite ArithmeticStampCopyProgram.copied_rename in actual.
 pose (s:=ren f (cells p V Z W R)).
 assert (eq:derives J (Eq label (rn f a))).
 { eapply (ArithmeticStampCopyFunctionality.agree J s (rn f d)(rn f n)(rn f t)(rn f l)(rn f g)(rn f h)(rn f k) label (rn f a));
   [exact sm|exact cm|exact old|eapply and_right;exact data|exact actual]. }
 pose proof (mv _ D) as dm;unfold model_at in dm;rewrite ArithmeticRankedRedexProgram.model_rename in dm.
 pose proof (mv _ Q) as qm;unfold model_at in qm;rewrite ArithmeticRankedRedexProgram.model_rename in qm.
 pose proof (mv _ B) as seen;unfold entry in seen;rewrite ArithmeticRankedRedexProgram.fact_rename in seen.
 eapply (ArithmeticRankedGradeFunctionality.unique J (ren f (dst p))(ren f q) (rn f(p 9))(rn f m)(rn f e)(rn f N)(rn f u)(rn f a)(rn f g) flag (rn f v)(rn f w));[exact dm|exact qm| |exact seen].
 eapply ArithmeticFactTransport.transport;[|eapply and_left;eapply and_right;eapply and_left;exact data];repeat first [split|exact tt|apply eq_reflexivity|exact eq].
Qed.
End ArithmeticCopiedGradeRecovery.
Print Assumptions ArithmeticCopiedGradeRecovery.recover.
