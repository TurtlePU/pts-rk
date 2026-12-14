(** The original successor order splits by whether a chosen subset exhausts
    the successor. A missing point below it can replace the successor point. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics HSetoidCardinalRelations HCardinalBoundedFormulas.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets RelativeCardCore
 RelativeCardOrdinals RelativeCardPairs RelativeCardTables RelativeCardTerms RelativeCardValues RelativeCardZero
 RelativeCardIdentity RelativeCardOrdered RelativeCardMaps RelativeCardInduction RelativeCardCompose RelativeCardLanguage RelativeCardPoint RelativeCardExtend RelativeCardSum RelativeCardSplit.
Import ListNotations.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation X := (hs_carrier M).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation ordered := (RelativeCardPairs.opair B M).
Local Abbreviation edge := (RelativeCardIdentity.edge B M).
Local Abbreviation eqc := (RelativeCardZero.equivalent B M).
Local Abbreviation df := (RelativeCardMaps.definable B M).
Local Abbreviation iso := (RelativeCardMaps.iso B M).
Local Abbreviation refl := (RelativeHLogic.refl B M hm).
Local Abbreviation sym := (RelativeHLogic.sym B M hm).
Local Abbreviation trans := (RelativeDomain.trans B M hm).
Local Abbreviation sub := (RelativeCardSets.included B M).
Local Abbreviation succ := (RelativeCardOrdinals.successor B M).
Local Abbreviation tm := (hs_term_denote M).

Local Abbreviation below := (RelativeCardZero.below B M).
Theorem next a b s (ca:core a)(cb:core b)(cs:core s)(sn:succ b s):
 below a s <-> J(below a b \/ eqc a s).
Proof.
 pose proof(RelativeCardPoint.literal B M b s sn)as js.
 pose proof(RelativeCardPoint.old B M b b s js)as inc.
 pose proof(RelativeCardPoint.tip B M hm b b s js)as bs.
 split.
 - intros small no;apply small;intros [x [xs ax]]. pose proof(RelativeCardCore.subset_core B M hm x s xs cs)as cx.
   assert(bx:R b x).
   { intro deny. apply no;left;apply RelativeR.unit;exists x;split;[|exact ax].
     intros z zx reject. apply(proj1(js z)(xs z zx));intros [zb|eq];[exact(zb reject)|].
     exact(proj1(RelativeHLogic.mem_congr B M hm z b x x eq(refl x))zx deny). }
   assert(missing:J(exists z,R z b /\ (R z x->B))).
   { intro deny. apply no;right. apply(RelativeCardCompose.compose B M hm a x s ca cs ax).
     apply(RelativeCardIdentity.from_equality B M hm x s cx),RelativeCardSets.extensional;[exact hm|].
     intro z;split;[apply xs|]. intros zs reject. apply(proj1(js z)zs);intros [zb|eq].
     - apply deny;exists z;auto.
     - exact(proj2(RelativeHLogic.mem_congr B M hm z b x x eq(refl x))bx reject). }
   apply missing;intros [z [zb absent]].
   apply(RelativeCardSplit.remove B M hm x b cx);intros [w [cw cut]].
   pose proof(RelativeCardSplit.inside B M b b s x w js xs cut)as wb.
   apply(RelativeCardSplit.insert B M hm w z b cb wb zb);intros [y [cy [yb jy]]].
   apply no;left;apply RelativeR.unit;exists y;split;[exact yb|]. apply(RelativeCardCompose.compose B M hm a x y ca cy ax).
   apply(RelativeCardExtend.add_point B M hm w w b z x y cb (RelativeCardCore.member_core B M hm z b zb cb) cx cy).
   + exact(RelativeCardSplit.no_removed B M hm x b w cut).
   + intro zw;apply absent;exact(proj1(proj1(cut z)zw)).
   + exact(RelativeCardSplit.restore B M hm x b w cut bx).
   + exact jy.
   + exact(RelativeCardIdentity.reflexive B M hm w cw).
 - intros choice no;apply choice;intros [old|same].
   + apply old;intros [x [xb ax]]. apply no;exists x;split;[intros z zx;apply inc,xb,zx|exact ax].
   + apply no;exists s;split;[intros z zs;exact zs|exact same].
Qed.
End Objects.
Print Assumptions next.
