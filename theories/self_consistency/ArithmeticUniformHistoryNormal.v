(** A graded history whose source carries the typing provenance yields
    actual normality of its endpoint in a fresh full checker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticNormalizedModelExistence ArithmeticNormalCarrier ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticZeroStampObservation ArithmeticTypedModelSyntax ArithmeticRankedRedexProgram ArithmeticUniformStampObservers ArithmeticUniformSweepWitness ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformHistoryStamp ArithmeticUniformHistory ArithmeticNormalHistorySyntax ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticUniformHistoryNormal.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation limit:=ArithmeticNormalCarrier.limit.
Local Abbreviation live:=ArithmeticUniformHistoryStamp.live.
Local Abbreviation rules:=ArithmeticUniformSweepProvenance.rules.
Local Abbreviation supplied:=ArithmeticUniformSweepSite.supplied.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Definition read G A p N n t g (M:derives G (models p)) (F:derives G (conditions N)) (S:derives G (Le (p 1) (syntax_bound N)))
 (B:derives G (Le (limit(rank p)) (normal_bound N))) (T:derives G (live A p Zero n t g)):derives G (normal N n t).
Proof.
 eapply (ArithmeticUniformHistoryStamp.open_live G A p Zero n t g _ T);intros K f l h m E;rewrite normal_rename.
 pose (q:=ren f p);pose proof (m _ M) as mm;rewrite ArithmeticUniformStampObservers.models_ren in mm;pose proof (m _ F) as ff;rewrite conditions_rename in ff.
 pose proof (m _ B) as bb;cbn [rename_formula] in bb;rewrite ArithmeticNormalCarrier.limit_rename,ArithmeticUniformStampObservers.rank_ren in bb;pose proof (m _ S) as ss.
 eapply ex_elim;[exact (ArithmeticNormalizedModelExistence.exists_model K (limit(rank q)) (q 3) (Succ(q 1)) (Succ(limit(rank q))))|].
 match goal with |-derives (?D::?J) _=>pose (v:=ArithmeticSourceModelWitnesses.under_binder K D);pose proof (and_right _ _ _ (here J D)) as mt end;unfold shift_formula;rewrite normal_rename;pose (z:=ren Datatypes.S q).
 eapply (ArithmeticZeroStampObservation.project _ (rename_parameters Datatypes.S (rename_parameters f N)) (rank z) (z 1) (z 3) (shift_term(rn f n)) (shift_term(rn f t)) (shift_term(rn f g)) (rank z) (z 4) (shift_term l) (shift_term h) (Var 0)).
 - pose proof (v _ ff) as H;rewrite conditions_rename in H;exact H.
 - pose proof (v _ mm) as H;rewrite ArithmeticUniformStampObservers.models_ren in H;eapply and_left;exact H.
 - unfold shift_term in mt;rewrite ArithmeticNormalCarrier.limit_rename,ArithmeticUniformStampObservers.rank_ren in mt;exact mt.
 - exact (v _ ss).
 - pose proof (v _ bb) as H;cbn [rename_formula] in H;rewrite ArithmeticNormalCarrier.limit_rename,ArithmeticUniformStampObservers.rank_ren in H;exact H.
 - apply reflexive.
 - pose proof (v _ mm) as H;rewrite ArithmeticUniformStampObservers.models_ren in H;pose proof (v _ E) as V;rewrite ArithmeticUniformSweepWitness.tracked_ren in V;apply and_intro;[eapply and_left;eapply and_right;exact H|eapply and_left;eapply and_left;exact V].
Qed.
Theorem normal G A p q n t u len H g N (laws:rules A) (U:derives G (supplied p q len)) (C:derives G (ArithmeticUniformSweepSite.allowed A p q)) (T:derives G (live A p len n t g))
 (O:derives G (hist (q 0) (q 5) n t u len H)) (M:derives G (conditions N)) (S:derives G (Le (p 1) (syntax_bound N))) (B:derives G (Le (limit(rank p)) (normal_bound N))):derives G (ArithmeticHereditaryNormalSyntax.normal N n u).
Proof. exact (read _ _ _ _ _ _ _ (and_left _ _ _ U) M S B (ArithmeticUniformHistory.descend _ _ _ _ _ _ _ _ _ _ laws U C T O)). Qed.
Theorem fresh G A p q n t u len H g Z (laws:rules A) (U:derives G (supplied p q len)) (C:derives G (ArithmeticUniformSweepSite.allowed A p q)) (T:derives G (live A p len n t g))
 (O:derives G (hist (q 0) (q 5) n t u len H)) (use:forall K f N,ext G K f->derives K (conditions N)->derives K (ArithmeticHereditaryNormalSyntax.normal N (rn f n) (rn f u))->derives K (rename_formula f Z)):derives G Z.
Proof.
 pose proof (ArithmeticUniformHistory.descend _ _ _ _ _ _ _ _ _ _ laws U C T O) as E.
 eapply (ArithmeticSourceModelWitnesses.with_model G (Add (p 1) (limit(rank p))));intros K f R F V W m _ _ _ _ N;eapply (use _ _ _ m N).
 eapply (read K A (ren f p) _ (rn f n) (rn f u) (rn f g));[pose proof (m _ (and_left _ _ _ U)) as M;rewrite ArithmeticUniformStampObservers.models_ren in M;exact M|exact N|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticTypedModelSyntax.syntax_cover]|eapply transitive;[|apply ArithmeticTypedModelSyntax.normal_cover];rewrite <-ArithmeticUniformStampObservers.rank_ren,<-ArithmeticNormalCarrier.limit_rename;apply ArithmeticDigitBounds.extend_left|pose proof (m _ E) as ee;rewrite ArithmeticUniformHistoryStamp.live_ren in ee;exact ee].
Qed.
End ArithmeticUniformHistoryNormal.
Print Assumptions ArithmeticUniformHistoryNormal.fresh.
