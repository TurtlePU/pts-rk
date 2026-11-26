(** A recursively typed normal source has the complete physical subtree
    certificate. The source policy is needed only at the operator of an
    original normalized application with its own authentic product grades. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData ArithmeticRankStampShiftFrame
 ArithmeticRankedOccurrenceInduction ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopyInduction ArithmeticFusedOccurrenceCopyHead
 ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkActive ArithmeticFusedSelectedTypedMarkNodes ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedTypedMarkGood.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation seed:=ArithmeticFusedSelectedTypedMarkNodes.seed.
Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation model:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation canon:=ArithmeticFusedOccurrenceCopyCanonicalQuery.motive. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key.
Local Abbreviation rank:=ArithmeticRankedRedexCases.model_at. Local Abbreviation ent:=ArithmeticRankedRedexCases.entry. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation raw:=ArithmeticRankedRedexCases.source. Local Abbreviation lab:=ArithmeticRankedRedexCases.stamp. Local Abbreviation kind:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation join:=ArithmeticFusedSelectedTypedMarkNodes.kids. Local Abbreviation slots:=ArithmeticFusedSelectedTypedMarkActive.fields.
Local Abbreviation obs0:=ArithmeticFusedSelectedTypedMarkActive.motive. Local Abbreviation params:=ArithmeticFusedOccurrenceCopyInduction.pack. Local Abbreviation loc:=ArithmeticFusedSelectedTypedMarkNodes.locals.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp.
Definition head Q p (b:bool)(s:nat->term):=if b then Eq Zero Zero else key(canon Q)true p(s 1)(s 2)(s 4)(s 7)(s 10).
Definition goal Q X Z p b (s:nat->term):=And(join X Z b(s 1)(s 2)(s 3)(s 4)(s 5))(head Q p b s).
Lemma goal_ren Q X Z p b s f:rename_formula f(goal Q X Z p b s)=goal Q(ren f X)(rn f Z)(rr f p)b(rr f s).
Proof. unfold goal,head;cbn [rename_formula];rewrite ArithmeticFusedSelectedTypedMarkNodes.kids_ren;f_equal;destruct b;[reflexivity|apply ArithmeticRankedOccurrenceInduction.test_rename]. Qed.
Definition at_row G Q X Z p b v s D T (M:derives G(ready X))(S:derives G(model X Z))(P:derives G(rank(pars p)))(get:seed G Q X Z p)
 (R:derives G(row X Z(s 1)D(raw(kind b v)s)T(lab(kind b v)s)))(ch:ArithmeticRankedRedexCases.data G(kind b v)(pars p)s):derives G(goal Q X Z p b s).
Proof.
 destruct b;[destruct v;apply and_intro;first[apply eq_reflexivity|eapply(ArithmeticFusedSelectedTypedMarkNodes.binder _ _ _ true);[exact S|exact R]|eapply(ArithmeticFusedSelectedTypedMarkNodes.binder _ _ _ false);[exact S|exact R]]|].
 eapply(ArithmeticFusedSelectedTypedMarkNodes.application G Q X Z p(s 1)D(s 2)(s 3)T(s 4)(s 5)(s 7)(s 10)(s 0)(s 8)(s 6)(ArithmeticRankedRedexCases.first_flag(kind false v)s) M S P R(snd ch)(fst ch)get).
Qed.
Definition node G Q X Z p b v s (M:derives G(ready X))(S:derives G(model X Z))(P:derives G(rank(pars p)))(get:seed G Q X Z p)
 (R:derives G(loc X Z(s 1)(raw(kind b v)s)(lab(kind b v)s)))(ch:ArithmeticRankedRedexCases.data G(kind b v)(pars p)s):derives G(goal Q X Z p b s).
Proof.
 eapply(ArithmeticFusedSelectedTypedMarkActive.open_row G X Z p(s 1)(raw(kind b v)s)(lab(kind b v)s));[exact R|];intros K f D T mv0 actual.
 rewrite goal_ren;rewrite ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in actual.
 eapply(at_row K Q(ren f X)(rn f Z)(rr f p)b v(rr f s)D T);[pose proof(mv0 _ M)as mx;rewrite ArithmeticSelectedStampLeaves.ready_ren in mx;exact mx|
 pose proof(mv0 _ S)as sz;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren in sz;exact sz| |exact(ArithmeticFusedSelectedTypedMarkNodes.lift _ _ _ _ _ _ _ mv0 get)|exact actual|].
 - pose proof(mv0 _ P)as pm;unfold rank in pm;cbn [pars]in pm;rewrite ArithmeticRankedRedexProgram.model_rename,ArithmeticUniformStampObservers.rank_ren in pm;exact pm.
 - destruct b,v;destruct ch as [a c];split;match goal with |-ArithmeticRankedRedexCases.left _ _ _ _=>pose proof(mv0 _ a)as e|_=>pose proof(mv0 _ c)as e end;
   unfold ArithmeticRankedRedexCases.left,ArithmeticRankedRedexCases.right,ent in e;cbn [pars]in e;rewrite ArithmeticRankedRedexProgram.fact_rename,ArithmeticUniformStampObservers.rank_ren in e;exact e.
Qed.
Theorem tree G Q X Z p n D t T l d g h (M:derives G(ready X))(S:derives G(model X Z))(P:derives G(rank(pars p)))
 (get:seed G Q X Z p)(R:derives G(row X Z n D t T l))(H:derives G(ent(pars p)d n t l g h)):derives G(good(canon Q)p n t l).
Proof.
 eapply(ArithmeticFusedOccurrenceCopyInduction.run G(canon Q)obs0 2 p(slots X Z)d n t l g h);[exact P|exact H| |exact(ArithmeticFusedSelectedTypedMarkActive.activated _ _ _ _ _ _ _ _ _ R)].
 intros K f b v s mv0;cbn zeta;intros top _ ch current.
 pose proof(mv0 _ M)as mx;rewrite ArithmeticSelectedStampLeaves.ready_ren in mx;pose proof(mv0 _ S)as tab;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren in tab.
 pose proof(mv0 _ P)as pm;unfold rank in pm;cbn [pars]in pm;rewrite ArithmeticRankedRedexProgram.model_rename,ArithmeticUniformStampObservers.rank_ren in pm.
 assert(active:derives K(loc(ren f X)(rn f Z)(s 1)(raw(kind b v)s)(lab(kind b v)s))).
 { unfold loc,ArithmeticFusedSelectedTypedMarkActive.active;cbn [params slots Nat.add Nat.ltb Nat.leb];rewrite <-ArithmeticFusedSelectedTypedMark.size_ren;exact current. }
 pose(next:=node K Q(ren f X)(rn f Z)(rr f p)b v s mx tab pm(ArithmeticFusedSelectedTypedMarkNodes.lift _ _ _ _ _ _ _ mv0 get)active ch).
 split.
 - apply and_intro;apply or_right;
   [change(derives K(ArithmeticFusedSelectedTypedMarkActive.active(params 2(rr f p)(rr f(slots X Z)))(s 1)(s 2)(s 4)))|
    change(derives K(ArithmeticFusedSelectedTypedMarkActive.active(params 2(rr f p)(rr f(slots X Z)))(ArithmeticBinaryConstructors.next(ArithmeticRankedRedexCases.node(kind b v))(s 1))(s 3)(s 5)))];
   unfold ArithmeticFusedSelectedTypedMarkActive.active;cbn [params slots Nat.add Nat.ltb Nat.leb];unfold rr;change (rr f (slots X Z) 1) with (rn f (ArithmeticFusedSelectedTypedMark.size X)) in *;try rewrite ArithmeticFusedSelectedTypedMark.size_ren;
   [eapply and_left;eapply and_left;exact next|destruct b,v;eapply and_right;eapply and_left;exact next].
 - destruct b,v;first[apply ArithmeticFusedOccurrenceCopyCanonicalQuery.response|exact tt|eapply and_right;exact next].
Qed.
End ArithmeticFusedSelectedTypedMarkGood.
Print Assumptions ArithmeticFusedSelectedTypedMarkGood.tree.
