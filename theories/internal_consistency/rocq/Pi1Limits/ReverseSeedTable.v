From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Theories HSetoidSemantics HNativeBoundedGraphs HNativeAddition.
From AppendixA Require Import FiniteCodes FiniteModel.
From EqualityPatterns Require Ordinals.
From FiniteArithmetic Require Atoms GraphTable.
From Pi1Limits Require ReverseSeedCodes ReverseFiniteNames.
Unset Implicit Arguments.
Module F:=FiniteModel.
Section Level.
Variable k:nat.
Local Abbreviation M := (F.model k).
Local Abbreviation name := (Atoms.names k).
Local Abbreviation slot := (GraphTable.slot k).
Lemma below a i b (na:name a i) : F.inc k b a <-> exists j,j<i /\ name b j.
Proof. unfold F.inc;rewrite na,Ordinals.below;reflexivity. Qed.
Lemma member_at a i b j (na:name a i)(nb:name b j):F.inc k b a <-> j<i.
Proof. rewrite (below _ _ _ na);split;[intros(l & lt & nl);unfold Atoms.names in *;rewrite nb in nl;apply Ordinals.ordinal_inj in nl;lia|eauto]. Qed.
Lemma same a i b (na:name a i)(nb:name b i):a=b.
Proof. apply F.ext;transitivity(ordinal i);[exact na|symmetry;exact nb]. Qed.
Lemma index a i j (ni:name a i)(nj:name a j):i=j.
Proof. apply Ordinals.ordinal_inj;transitivity(F.val k a);[symmetry|];assumption. Qed.
Variable d:nat.
Variable g:nat->nat->nat.
Hypothesis room:4+d<=k.
Definition carrier:=F.box k(ReverseSeedCodes.table d g).
Lemma code : F.val k carrier=ReverseSeedCodes.table d g.
Proof. apply F.unbox;eapply Nat.lt_le_trans;[apply ReverseSeedCodes.table_room|apply tower_mono;lia]. Qed.
Lemma entries a b c : hnb_rel M carrier a b c <->
 exists x y,x<d /\ y<d /\ g x y<d /\ name a x /\ name b y /\ name c (g x y).
Proof.
 rewrite ReverseSeedCodes.relation_exact,code,ReverseSeedCodes.table_member;split.
 - intros(x & y & hx & hy & hz & eq);apply ReverseSeedCodes.triple_eq in eq as [ax [by_ cz]];eauto 8.
 - intros(x & y & hx & hy & hz & ax & by_ & cz);exists x,y;rewrite ax,by_,cz;auto.
Qed.
Lemma known a x b y c (ax:name a x)(by_:name b y):hnb_rel M carrier a b c <->
 x<d /\ y<d /\ g x y<d /\ name c (g x y).
Proof.
 rewrite entries;split;[intros(l & r & hl & hr & hv & al & br & cv);
 rewrite (index _ _ _ ax al),(index _ _ _ by_ br);auto|intros;exists x,y;tauto].
Qed.
Lemma clean : hnb_no_junk M (slot d) carrier.
Proof.
 intros t member;change (FiniteCodes.member(F.val k t)(F.val k carrier))in member.
 rewrite code,ReverseSeedCodes.table_member in member;destruct member as(x & y & hx & hy & hz & eq).
 assert(ns:forall i,i<=d->name(slot i)i)by(intros;apply GraphTable.named;lia).
 assert(within:forall i,i<d->F.inc k (slot i)(slot d)) by(intros;apply(proj2(member_at _ _ _ _ (ns d ltac:(lia))(ns i ltac:(lia))));assumption).
 exists(slot x),(slot y),(slot(g x y));split;[apply within,hx|];split;[apply within,hy|];split;[apply within,hz|].
 apply ReverseSeedCodes.triple_exact.
 rewrite (ns x ltac:(lia)),(ns y ltac:(lia)),(ns (g x y) ltac:(lia));exact eq.
Qed.
Lemma functional : hna_functional M carrier.
Proof.
 intros a b c v hc hv;apply entries in hc as (x & y & hx & hy & hz & ax & by_ & cz).
 apply (known a x b y v ax by_) in hv as [_ [_ [_ vz]]];exact(same _ _ _ cz vz).
Qed.
End Level.
Print Assumptions clean.
Print Assumptions known.
