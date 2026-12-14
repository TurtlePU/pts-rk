(** Install one fixed source query table in the live history of the
    selected classifier. Its root and both child projections follow the
    same substitution, cutoff, source selection and physical stamp. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticSelectedStampWitness ArithmeticSelectedStampStorage
 ArithmeticSelectedStampLeaves ArithmeticOriginalApplicationOccurrences ArithmeticOccurrenceCopyDescent ArithmeticFusedSelectedApplication
 ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedSpineTable ArithmeticFusedSelectedQuery ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryTable
 ArithmeticFusedSelectedQueryChildren ArithmeticFusedSelectedLive ArithmeticFusedSelectedClassifier ArithmeticFusedSelectedObserver ArithmeticFusedSelectedOrigins
 ArithmeticParallelPassObservation ArithmeticObservedPassScope ArithmeticUniformSweepSite ArithmeticUniformHistoryStamp ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedQueryStart.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation app:=(binary TApp).
Local Abbreviation label:=ArithmeticFusedSelectedApplication.label. Local Abbreviation row:=ArithmeticFusedSelectedSpineSyntax.row.
Local Abbreviation sel:=ArithmeticSelectedStampStorage.sel. Local Abbreviation bok:=ArithmeticFusedSelectedQueryTable.book.
Local Abbreviation bound:=ArithmeticFusedSelectedQuerySource.cap. Local Abbreviation ext:=ArithmeticFusedSelectedQuery.store.
Local Abbreviation inherited:=ArithmeticFusedSelectedQueryChildren.inherited. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation packet:=ArithmeticFusedSelectedObserver.packet.
Local Abbreviation copy:=ArithmeticFusedSelectedClassifier.box. Local Abbreviation keep:=ArithmeticFusedSelectedLive.keep.
Local Abbreviation lexical:=ArithmeticFusedSelectedOrigins.motive. Local Abbreviation live:=ArithmeticUniformHistoryStamp.live.
Local Abbreviation supplied:=ArithmeticUniformSweepSite.supplied. Local Abbreviation allowed:=ArithmeticUniformSweepSite.allowed.
Definition setup n D table (s:fs) C g j:=match j with
 |0=>n|1=>D|2=>table|3=>s 26|4=>s 34|5=>s 17|6=>s 11|7=>g|S(S(S(S(S(S(S(S i)))))))=>copy s C i end.
Definition active (p q:fs)d n t g:=And(supplied p q d)(And(allowed lexical p q)(live lexical p d n t g)).
Lemma active_ren p q d n t g f:rename_formula f(active p q d n t g)=active (act f p)(act f q)(rn f d)(rn f n)(rn f t)(rn f g).
Proof. unfold active;cbn [rename_formula];rewrite ArithmeticUniformSweepSite.supplied_ren,ArithmeticUniformSweepSite.allowed_ren,ArithmeticUniformHistoryStamp.live_ren;reflexivity. Qed.
Theorem at_packet G X n D table fn x T o g p s owner control C l h result
 (receipt:packet G p s owner (ArithmeticObservedPassScope.cost control)C l h)(pass:derives G(ArithmeticParallelPassObservation.frame control))
 (line:derives G(row X table(app fn x)T(label o)))
 (guard:derives G(sel (obs X)(selections X)n(s 34)(app fn x)(label o)g))
 (raw:derives G(Eq(s 30)(app fn x)))(mark:derives G(Eq(s 31)(label o)))
 (go:forall J f tab,mv G J f->let w:=act f(setup n D table s C g) in
   let history:=ext (act f(keep p s owner))tab (bound (ren f X)w) in
   derives J(bok (ren f X)w tab)->derives J(cm(box w))->
   derives J(inherited (ren f X)w(app(rn f fn)(rn f x))(rn f T)(rn f(label o))(rn f(s 36))(rn f l))->
   derives J(active history (act f control)(rn f(s 9))(rn f(s 26))(rn f(s 36))(rn f(s 32)))->
   derives J(ArithmeticFusedSelectedLive.exact_stamp history (rn f(s 9))(rn f(s 26))(rn f(s 36))(rn f l)(rn f(s 32))(rn f h))->
   derives J(rename_formula f result)):derives G result.
Proof.
 pose (w:=setup n D table s C g);pose (k:=keep p s owner).
 pose (now:=ArithmeticFusedSelectedClassifier.occurrence _ _ _ _ _ _ _ _ receipt).
 assert (root:derives G(inherited X w(app fn x)T(label o)(s 36)l)).
 { apply and_intro;[apply or_right;exact line|apply and_intro;[exact guard|]].
   apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;eapply and_right;exact now]|eapply ArithmeticFactTransport.transport;[|do 2 eapply and_right;exact now]];
   repeat first [split|exact tt|apply eq_reflexivity|exact raw|exact mark]. }
 assert (started:derives G(active k control (s 9)(s 26)(s 36)(s 32))) by exact (ArithmeticFusedSelectedLive.at_pass G p s owner control C l h receipt pass).
 eapply ex_elim;[exact (ArithmeticFusedSelectedQueryTable.fresh G X w)|].
 match goal with |-derives (?A::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G A) end.
 eapply (go _ S (Var 0)m);[eapply and_right;apply here| | | |].
 - pose proof (m _ (and_left _ _ _ now)) as c;rewrite ArithmeticOccurrenceCopyDescent.models_ren in c;exact c.
 - pose proof (m _ root) as rr;rewrite ArithmeticFusedSelectedQueryChildren.inherited_ren,ArithmeticBinaryConstructors.binary_rename in rr;exact rr.
 - pose proof (m _ started) as st;rewrite active_ren in st;exact st.
 - pose proof (m _ (ArithmeticFusedSelectedLive.literal _ _ _ _ _ _ _ _ receipt)) as actual;rewrite ArithmeticFusedSelectedLive.exact_stamp_ren in actual;exact actual.
Qed.
End ArithmeticFusedSelectedQueryStart.
Print Assumptions ArithmeticFusedSelectedQueryStart.at_packet.
