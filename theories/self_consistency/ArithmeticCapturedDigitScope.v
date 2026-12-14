(** A contraction row uses intermediate terms with their actual scope. The
    original scope and bounds are sufficient even when the history observer
    and the temporary scope table are different. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticParallelPassModels ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticParallelPassData
 ArithmeticProjectedSweepWindow ArithmeticProjectedRawInput ArithmeticProjectedNormalSweeps ArithmeticSuperdevelopmentHistoryBounds ArithmeticParallelRoundsCertificate ArithmeticParallelRoundSortAgreement
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticNormalHistorySyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTowerRowSyntax
 ArithmeticProjectedSweepTerms ArithmeticSourceLocations ArithmeticSubstitutionModelRecovery ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticTermTowerBounds ArithmeticDomainSyntax ArithmeticTypedSourceLocalWindows.
Module ArithmeticCapturedDigitScope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation start:=ArithmeticProjectedSweepWindow.start_at.
Local Abbreviation value:=ArithmeticProjectedSweepWindow.start_value.
Local Abbreviation finish:=ArithmeticProjectedSweepWindow.end_at.
Local Abbreviation out:=ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation src:=ArithmeticProjectedSweepWindow.source.
Local Abbreviation useg:=ArithmeticProjectedSweepWindow.supplied_tower.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation digit0:=ArithmeticBoundedDigits.digitF.
Local Abbreviation sub W R x t y:=(fact R (Succ W) Substitute [Zero;x;t;y]).
Local Abbreviation it:=iterate.
Local Opaque iterate.
Definition scoped_equal G n t u (T:sc G n t)(E:derives G (Eq t u)):sc G n u.
Proof. destruct T as [W [R [m s]]];exists W,R;split;[exact m|eapply ArithmeticFactTransport.transport;[|exact s];repeat first [split|apply eq_reflexivity|exact tt|exact E]]. Defined.
Definition at_start G e mid r v p q n y u H k x (W:paid G e mid r v)(P:derives G (ArithmeticParallelPassBounds.ready (e 4) p))(M:derives G (ArithmeticParallelPassObservation.frame q))
 (src0:sc G n y)(N:derives G (Le (Add n y)(value mid)))(T:derives G (hist (q 0)(q 5) n y u r H))(EQ:derives G (Le k r))(D:derives G (digit0 H (Succ(q 0)) k x)):
 derives G (And (Le (Add n x)(out v))(ArithmeticParallelPassData.scope (e 4) p n x)).
Proof.
 destruct src0 as [U [R [m sy]]];destruct W as [sg ew a b rows sb].
 pose proof (ArithmeticParallelRoundsCertificate.scoped_input G (e 3)(e 4)(e 5)(e 6) n p y r (start mid)(value mid) U R P m sg (transitive _ _ _ _ rows ew) a N sy) as ss.
 eapply (ArithmeticSuperdevelopmentHistoryBounds.any_digit G p q (e 3)(e 4)(e 5)(e 6) n y u r H (start mid)(value mid) k x (finish mid r)(out v));[exact P|exact M|exact sg|exact rows|exact ew|exact T|exact a|exact b|exact N|do 3 eapply and_right;exact ss|exact EQ|exact D].
Qed.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Ltac carry m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Theorem at_digit G e mid r v q n y u H k x X (W:paid G e mid r v)(M:derives G (ArithmeticParallelPassObservation.frame q))
 (src0:sc G n y)(N:derives G (Le (Add n y)(value mid)))(T:derives G (hist (q 0)(q 5) n y u r H))(EQ:derives G (Le k r))(D:derives G (digit0 H (Succ(q 0)) k x))
 (go:forall J g,ext G J g->sc J (rn g n)(rn g x)->derives J (Le (Add (rn g n)(rn g x))(out (rn g v)))->derives J (rename_formula g X)):derives G X.
Proof.
 eapply (ArithmeticParallelPassModels.all_tables G (e 4));intros J g pp m bounds P.
 pose proof (m _ N) as h;cbn [rename_formula rename_term] in h;unfold value in h;rewrite iterate_rename in h.
 pose proof (at_start J (act g e)(moved g mid)(rn g r)(rn g v) pp (ren g q)(rn g n)(rn g y)(rn g u)(rn g H)(rn g k)(rn g x)
 (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ m W) P ltac:(carry m M ArithmeticParallelPassObservation.frame_rename) (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m src0) h ltac:(carry m T ArithmeticNormalHistorySyntax.history_rename) (m _ EQ) ltac:(carry m D ArithmeticBoundedDigitSubstitution.bounded_digit_rename)) as z.
 eapply (go J g m);[exists (ArithmeticParallelPassBounds.scopes (rn g (e 4))),(pp 2);split;[eapply and_left;do 2 eapply and_right;exact P|eapply and_right;exact z]|eapply and_left;exact z].
Qed.
End ArithmeticCapturedDigitScope.
Print Assumptions ArithmeticCapturedDigitScope.at_digit.
