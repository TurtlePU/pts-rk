(** Ackermann codes of the Kuratowski triples in the literal H graph.
    A table of triples over the domain ordinal d costs four extra ranks. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Theories Syntax HSetoidSemantics HSetoidCardinalSets HNativeBoundedGraphs.
From AppendixA Require Import FiniteCodes FiniteModel.
From EqualityPatterns Require Ordinals.
From FiniteArithmetic Require Atoms GraphTable.
From Pi1Limits Require ReverseFiniteNames.
Import ListNotations.
Unset Implicit Arguments.
Module F:=FiniteModel.

Definition pair a b := Nat.setbit (Nat.setbit 0 a) b.
Definition opair a b := pair (pair a a) (pair a b).
Definition triple a b c := opair (opair a b) c.
Lemma in_pair i a b : member i (pair a b) <-> i=a \/ i=b.
Proof. unfold pair,member;rewrite !Nat.setbit_eqb,Nat.bits_0,!Bool.orb_true_iff,!Nat.eqb_eq;intuition congruence. Qed.
Lemma pair_room a b r : a<tower r -> b<tower r -> pair a b<tower(S r).
Proof. intros ha hb;apply(proj2(low_bits _ _));intro i;rewrite in_pair;intros [->| ->];assumption. Qed.
Lemma opair_room a b r : a<tower r -> b<tower r -> opair a b<tower(S(S r)).
Proof. intros;apply pair_room;apply pair_room;assumption. Qed.
Lemma triple_room a b c r : a<tower r -> b<tower r -> c<tower r -> triple a b c<tower(4+r).
Proof. intros;apply opair_room;[apply opair_room;assumption|pose proof(tower_mono r (S(S r)) ltac:(lia));lia]. Qed.
Local Opaque pair.
Lemma pair_eq a b c d : pair a b=pair c d ->
 (a=c /\ b=d) \/ (a=d /\ b=c).
Proof.
 intro eq. assert(e:forall x,x=a \/ x=b <-> x=c \/ x=d)by(intro x;rewrite <-!in_pair,eq;reflexivity).
 pose proof(e a);pose proof(e b);pose proof(e c);pose proof(e d);intuition congruence.
Qed.
Lemma ordered_eq a b c d : opair a b=opair c d -> a=c /\ b=d.
Proof. unfold opair;intro eq;apply pair_eq in eq as [[ac bd]|[ad bc]];
 apply pair_eq in ac || apply pair_eq in ad;apply pair_eq in bd || apply pair_eq in bc;intuition congruence. Qed.
Local Opaque opair.
Lemma triple_eq a b c x y z : triple a b c=triple x y z -> a=x /\ b=y /\ c=z.
Proof. unfold triple;intro eq;apply ordered_eq in eq as [eq ->];apply ordered_eq in eq;tauto. Qed.

Local Transparent opair.
Section Level.
Variable k:nat.
Local Abbreviation M := (F.model k).
Local Abbreviation val := (F.val k).
Lemma pair_exact a b t : hcs_pair M a b t <-> val t=pair(val a)(val b).
Proof.
 split.
 - intro h;apply ReverseFiniteNames.read_members.
   + intros i mem;apply in_pair in mem as [->| ->];apply F.bound.
   + intro z;rewrite (h z),in_pair. change(z=a \/ z=b <-> val z=val a \/ val z=val b).
     split;[intros [->| ->];auto|intros [h1|h1];[left|right];apply F.ext;assumption].
 - intros eq z;change(member(val z)(val t)<->z=a \/ z=b);rewrite eq,in_pair.
   split;[intros [h1|h1];[left|right];apply F.ext;assumption|intros [->| ->];auto].
Qed.
Lemma ordered_exact a b t : hcs_opair M a b t <-> val t=opair(val a)(val b).
Proof.
 split.
 - intros(s & u & [hs hu] & ht);apply pair_exact in hs,hu,ht;now rewrite hs,hu in ht.
 - intro eq. unfold opair in eq. set(s:=pair(val a)(val a));set(u:=pair(val a)(val b)).
   assert(inside:forall i,member i (val t)->i<tower(S k))by(intros;pose proof(member_smaller _ _ H);pose proof(F.bound k t);lia).
   assert(hs:s<tower(S k)) by(apply inside;rewrite eq,in_pair;now left).
   assert(hu:u<tower(S k)) by(apply inside;rewrite eq,in_pair;now right).
   exists(F.box k s),(F.box k u);split;[split|];apply pair_exact;rewrite !F.unbox by assumption;assumption || reflexivity.
Qed.
Lemma triple_exact a b c t : hnb_triple M a b c t <-> val t=triple(val a)(val b)(val c).
Proof.
 split.
 - intros(u & h & g);apply ordered_exact in h,g;now rewrite h in g.
 - intro eq;set(u:=opair(val a)(val b)).
   assert(hu:u<tower(S k)).
   { set(s:=pair u u). assert(h:member s(val t))by(rewrite eq;unfold triple,opair at 1;apply in_pair;left;reflexivity).
     assert(g:member u s)by(apply in_pair;now left).
     pose proof(member_smaller _ _ h);pose proof(member_smaller _ _ g);pose proof(F.bound k t);lia. }
   exists(F.box k u);split;apply ordered_exact;rewrite F.unbox by assumption;assumption || reflexivity.
Qed.
Lemma relation_exact f a b c : hnb_rel M f a b c <-> member(triple(val a)(val b)(val c))(val f).
Proof.
 split.
 - intros(t & mem & h);apply triple_exact in h;now rewrite <-h.
 - intro mem;set(t:=triple(val a)(val b)(val c));assert(ht:t<tower(S k))by(pose proof(member_smaller _ _ mem);pose proof(F.bound k f);unfold t;lia).
   exists(F.box k t);unfold F.inc;split;[change(member(val(F.box k t))(val f))|apply triple_exact];rewrite F.unbox by assumption;auto.
Qed.
End Level.

Definition insert (xs:list nat) := fold_right (fun i a=>Nat.setbit a i) 0 xs.
Lemma in_insert xs i : member i (insert xs) <-> In i xs.
Proof. induction xs as [|x xs ih];[unfold member;cbn;rewrite Nat.bits_0;intuition discriminate|].
 change(Nat.testbit(Nat.setbit(insert xs)x)i=true <-> x=i \/ In i xs);rewrite Nat.setbit_eqb,Bool.orb_true_iff,Nat.eqb_eq;fold(member i(insert xs));rewrite ih;tauto. Qed.
Definition table (d:nat)(g:nat->nat->nat) := insert(flat_map(fun x=>
 flat_map(fun y=>if g x y <? d then [triple(ordinal x)(ordinal y)(ordinal(g x y))] else [])(seq 0 d))(seq 0 d)).
Lemma table_member d g t : member t (table d g) <-> exists x y,x<d /\ y<d /\ g x y<d /\ t=triple(ordinal x)(ordinal y)(ordinal(g x y)).
Proof.
 unfold table;rewrite in_insert,in_flat_map. split.
 - intros(x & hx & hy);apply in_flat_map in hy as(y & hy & hit).
   apply in_seq in hx,hy;destruct(g x y <? d)eqn:small;[|contradiction].
   apply Nat.ltb_lt in small;destruct hit as [eq|[]];exists x,y;repeat split;lia || congruence.
 - intros(x & y & hx & hy & small & ->);exists x;split;[apply in_seq;lia|].
   apply in_flat_map;exists y;split;[apply in_seq;lia|];rewrite(proj2(Nat.ltb_lt _ _)small);now left.
Qed.
Lemma table_room d g : table d g<tower(S(4+d)).
Proof. apply(proj2(low_bits _ _));intros t member;apply table_member in member as (x & y & hx & hy & hxy & ->).
 apply triple_room;first [eapply Nat.lt_le_trans;[apply ordinal_bound|apply tower_mono;lia]].
Qed.
Print Assumptions relation_exact.
Print Assumptions table_room.
