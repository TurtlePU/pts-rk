(** Initialize one history from the actual classifier copy. Its scope,
    cap and site permission hold even when the surrounding context is
    empty. Every original declaration common to the two parents is
    subsequently accessible by its original index and grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerFacts ArithmeticGuardedContractumAmbient ArithmeticTypedContractumDeclarations
 ArithmeticUniformStampObservers ArithmeticUniformSweepSite ArithmeticUniformHistoryStamp ArithmeticUniformSweepInduction ArithmeticUniformSweepWitness
 ArithmeticRankedCompactRows ArithmeticUniformRankedNodes ArithmeticUniformContractumRows ArithmeticObservedPassScope ArithmeticParallelPassObservation ArithmeticFusedSelectedObserver
 ArithmeticFusedSelectedLexical ArithmeticFusedSelectedOrigins ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedLive.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation guards:=ArithmeticUniformStampObservers.guard_size. Local Abbreviation supp:=ArithmeticUniformSweepSite.supplied.
Local Abbreviation enabled:=ArithmeticUniformSweepSite.allowed. Local Abbreviation live:=ArithmeticUniformHistoryStamp.live.
Local Abbreviation scope:=ArithmeticUniformSweepInduction.scope. Local Abbreviation motive0:=ArithmeticFusedSelectedOrigins.motive.
Local Abbreviation packet:=ArithmeticFusedSelectedObserver.packet.
Definition keep (p s o:fs) (j:nat):=match j with
 |15=>s 26|18=>s 0|19=>s 34|20=>s 29|21=>s 17|22=>s 11|23=>s 30|24=>s 31
 |25=>o 6|26=>o 5|27=>o 1|28=>o 0|_=>p j end.
Definition exact_stamp p d n t l g h:=And(scope p n t)(ArithmeticUniformSweepWitness.tracked motive0 p d n t l g h).
Lemma exact_stamp_ren p d n t l g h f:rename_formula f(exact_stamp p d n t l g h)=exact_stamp (ren f p)(rn f d)(rn f n)(rn f t)(rn f l)(rn f g)(rn f h).
Proof. unfold exact_stamp,scope;cbn [rename_formula];rewrite ArithmeticCheckerFacts.fact_rename,ArithmeticUniformSweepWitness.tracked_ren;reflexivity. Qed.
Theorem literal G p s o extra C l h (S:packet G p s o extra C l h):
 derives G(exact_stamp (keep p s o)(s 9)(s 26)(s 36)l(s 32)h).
Proof.
 pose (k:=keep p s o).
 pose (F:=ArithmeticFusedSelectedObserver.observed _ _ _ _ _ _ _ _ S).
 apply and_intro.
 - exact (ArithmeticFusedSelectedObserver.in_scope _ _ _ _ _ _ _ _ S).
 - apply and_intro;[eapply and_left;exact F|apply ArithmeticFusedSelectedOrigins.origin_in].
   apply ArithmeticFusedSelectedOrigins.introduce;intros J f i v m bi bv eligible.
   pose proof (m _ (and_right _ _ _ F)) as old;rewrite ArithmeticGuardedContractumAmbient.all_ren in old.
   pose (out:=ArithmeticTypedContractumDeclarations.choose J (ren f s)(ren f o)(guards(ren f p))(rn f(p 9))(rn f l)i v
      ltac:(rewrite <-ArithmeticUniformStampObservers.guard_ren;exact old) eligible).
   eapply ArithmeticFusedSelectedLexical.begin;[apply eq_reflexivity|eapply and_left;eapply and_right;exact eligible|exact out].
Qed.
Theorem start G p s o extra C l h (S:packet G p s o extra C l h):
 derives G (live motive0 (keep p s o)(s 9)(s 26)(s 36)(s 32)).
Proof.
 pose (at0:=literal _ _ _ _ _ _ _ _ S).
 exact (ArithmeticUniformHistoryStamp.pack G motive0 (keep p s o)(s 9)(s 26)(s 36)l(s 32)h (and_left _ _ _ at0)(and_right _ _ _ at0)).
Qed.
Theorem at_pass G p s o q C l h
 (S:packet G p s o (ArithmeticObservedPassScope.cost q) C l h)(F:derives G (ArithmeticParallelPassObservation.frame q)):
 derives G (And (supp (keep p s o)q(s 9))(And (enabled motive0 (keep p s o)q)(live motive0 (keep p s o)(s 9)(s 26)(s 36)(s 32)))).
Proof.
 apply and_intro;[apply and_intro;[exact (ArithmeticFusedSelectedObserver.graphs _ _ _ _ _ _ _ _ S)|apply and_intro;[exact F|apply and_intro]]|apply and_intro].
 - exact (ArithmeticFusedSelectedObserver.rounds _ _ _ _ _ _ _ _ S).
 - exact (ArithmeticFusedSelectedObserver.observer_room _ _ _ _ _ _ _ _ S).
 - apply ArithmeticFusedSelectedOrigins.enabled;[|exact (ArithmeticFusedSelectedObserver.source_room _ _ _ _ _ _ _ _ S)].
   pose (entry:=and_left _ _ _ (and_left _ _ _ (ArithmeticFusedSelectedObserver.observed _ _ _ _ _ _ _ _ S))).
   exact (ArithmeticRankedCompactRows.field G (ArithmeticUniformRankedNodes.pars p)(s 9)(s 26)(s 36) l (s 32)h 1 entry).
 - exact (start _ _ _ _ _ _ _ _ S).
Qed.
End ArithmeticFusedSelectedLive.
Print Assumptions ArithmeticFusedSelectedLive.at_pass.
