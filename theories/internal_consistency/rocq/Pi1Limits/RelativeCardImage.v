(** Direct and inverse images of subsets under a set-sized bijection.
    The same correspondence transports both powersets and the order relation. *)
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

Definition tracks a b f x y:=forall i j,R i a->R j b->edge f i j-> (R i x <-> R j y).
Lemma track_def a b f:df(tracks a b f).
Proof.
 apply RelativeCardLanguage.two.
 apply (RelativeCardLanguage.all B M (fun v=>forall j,R(v 0)a->R j b->edge f(v 0)j->(R(v 0)(v 1)<->R j(v 2)))).
 apply (RelativeCardLanguage.all B M (fun v=>R(v 1)a->R(v 0)b->edge f(v 1)(v 0)->(R(v 1)(v 2)<->R(v 0)(v 3)))).
 apply RelativeCardLanguage.implies;[apply(RelativeCardLanguage.at_mem B M(inl 1)(inr a))|].
 apply RelativeCardLanguage.implies;[apply(RelativeCardLanguage.at_mem B M(inl 0)(inr b))|].
 apply RelativeCardLanguage.implies;[apply(RelativeCardLanguage.at_relation B M _ (RelativeCardCompose.edge_def B M f)(inl 1)(inl 0))|].
 apply RelativeCardLanguage.both;apply RelativeCardLanguage.implies;first [apply(RelativeCardLanguage.at_mem B M(inl 1)(inl 2))|apply(RelativeCardLanguage.at_mem B M(inl 0)(inl 3))].
Qed.
Definition image f x j:=J(exists i,R i x /\ edge f i j).
Definition preimage f y i:=J(exists j,R j y /\ edge f i j).
Lemma image_def f x:RelativeCardSets.definable B M (image f x).
Proof.
 exists(Ex(And(mem(Var 0)(Var 2))(hcs_edge_formula(Var 3)(Var 0)(Var 1)))),(fun i=>match i with 0=>x|_=>f end).
 split;[reflexivity|]. intro j;rewrite RelativeHLogic.existential;apply RelativeR.congr;split;intros [i h];exists i;
 [now rewrite RelativeHLogic.conjunction,RelativeCardIdentity.edge_read in h|now rewrite RelativeHLogic.conjunction,RelativeCardIdentity.edge_read].
Qed.
Lemma preimage_def f y:RelativeCardSets.definable B M (preimage f y).
Proof.
 exists(Ex(And(mem(Var 0)(Var 2))(hcs_edge_formula(Var 3)(Var 1)(Var 0)))),(fun i=>match i with 0=>y|_=>f end).
 split;[reflexivity|]. intro i;rewrite RelativeHLogic.existential;apply RelativeR.congr;split;intros [j h];exists j;
 [now rewrite RelativeHLogic.conjunction,RelativeCardIdentity.edge_read in h|now rewrite RelativeHLogic.conjunction,RelativeCardIdentity.edge_read].
Qed.
Lemma direct a b f x (cb:core b)(map:iso a b(edge f))(xa:sub x a):
 J(exists y,core y /\ sub y b /\ tracks a b f x y).
Proof.
 destruct map as [ft fb fu fi]. intro no. apply(RelativeCardCore.comprehension B M hm b _ cb (image_def f x)).
 intros [y [cy spec]];apply no;exists y;split;[exact cy|];split;[intros j jy;exact(proj1(proj1(spec j)jy))|].
 intros i j ia jb ij;split.
 - intro ix;apply spec;split;[exact jb|apply RelativeR.unit;exists i;auto].
 - intros jy deny;apply(proj2(proj1(spec j)jy));intros [k [kx kj]].
   exact(proj1(RelativeHLogic.mem_congr B M hm k i x x (fi k i j(xa k kx)ia jb kj ij)(refl x))kx deny).
Qed.
Lemma inverse a b f y (ca:core a)(map:iso a b(edge f))(yb:sub y b):
 J(exists x,core x /\ sub x a /\ tracks a b f x y).
Proof.
 destruct map as [ft fb fu fi]. intro no. apply(RelativeCardCore.comprehension B M hm a _ ca (preimage_def f y)).
 intros [x [cx spec]];apply no;exists x;split;[exact cx|];split;[intros i ix;exact(proj1(proj1(spec i)ix))|].
 intros i j ia jb ij;split.
 - intros ix deny;apply(proj2(proj1(spec i)ix));intros [k [ky ik]].
   exact(proj1(RelativeHLogic.mem_congr B M hm k j y y (fu i k j ia(yb k ky)jb ik ij)(refl y))ky deny).
 - intro jy;apply spec;split;[exact ia|apply RelativeR.unit;exists j;auto].
Qed.
Theorem powers a b p q (ca:core a)(cb:core b)(cp:core p)(cq:core q)
 (hp:RelativeCardCore.power B M a p)(hq:RelativeCardCore.power B M b q)(eq:eqc a b):eqc p q.
Proof.
 apply RelativeHLogic.stable;intro no;apply(RelativeCardMaps.read B M a b eq);intros [f m].
 apply no,(RelativeCardMaps.realize B M hm p q _ cp cq (track_def a b f));constructor.
 - intros x xp deny;apply(direct a b f x cb m (proj1(hp x)xp));intros [y [_ [yb h]]];apply deny;exists y;auto using (proj2(hq y)).
 - intros y yq deny;apply(inverse a b f y ca m (proj1(hq y)yq));intros [x [_ [xa h]]];apply deny;exists x;auto using (proj2(hp x)).
 - intros x y z xp yq zq p1 p2. apply RelativeCardSets.extensional;[exact hm|]. intro j;split;intros jy deny;
   [pose proof(proj1(hq y)yq j jy)as jb|pose proof(proj1(hq z)zq j jy)as jb];
   apply(RelativeCardMaps.back B M a b _ m j jb);intros [i [ia ij]].
   + exact(proj1(p2 i j ia jb ij)(proj2(p1 i j ia jb ij)jy)deny).
   + exact(proj1(p1 i j ia jb ij)(proj2(p2 i j ia jb ij)jy)deny).
 - intros x y z xp yp zq p1 p2. apply RelativeCardSets.extensional;[exact hm|]. intro i;split;intros ix deny;
   [pose proof(proj1(hp x)xp i ix)as ia|pose proof(proj1(hp y)yp i ix)as ia];
   apply(RelativeCardMaps.forth B M a b _ m i ia);intros [j [jb ij]].
   + exact(proj2(p2 i j ia jb ij)(proj1(p1 i j ia jb ij)ix)deny).
   + exact(proj2(p1 i j ia jb ij)(proj1(p2 i j ia jb ij)ix)deny).
Qed.
Lemma restricted a b f x y (cx:core x)(cy:core y)(xa:sub x a)(yb:sub y b)(map:iso a b(edge f))
 (h:tracks a b f x y):eqc x y.
Proof.
 destruct map as [ft fb fu fi]. apply(RelativeCardMaps.realize B M hm x y _ cx cy (RelativeCardCompose.edge_def B M f));constructor.
 - intros i ix no;apply(ft i(xa i ix));intros [j [jb ij]];apply no;exists j;split;[apply(proj1(h i j(xa i ix)jb ij)),ix|exact ij].
 - intros j jy no;apply(fb j(yb j jy));intros [i [ia ij]];apply no;exists i;split;[apply(proj2(h i j ia(yb j jy)ij)),jy|exact ij].
 - intros i j k ix jy ky;exact(fu i j k(xa i ix)(yb j jy)(yb k ky)).
 - intros i j k ix jx ky;exact(fi i j k(xa i ix)(xa j jx)(yb k ky)).
Qed.
Theorem order a b a' b' (ca:core a)(ca':core a')(cb:core b)(cb':core b')(aa:eqc a a')(bb:eqc b b')
 (old:RelativeCardZero.below B M a b):RelativeCardZero.below B M a' b'.
Proof.
 intro no;apply old;intros [x [xb ax]]. pose proof(RelativeCardCore.subset_core B M hm x b xb cb)as cx.
 apply(RelativeCardMaps.read B M b b' bb);intros [f m]. apply(direct b b' f x cb' m xb);intros [y [cy [yb h]]].
 apply no;exists y;split;[exact yb|]. apply (RelativeCardCompose.compose B M hm a' x y ca' cy).
 - apply (RelativeCardCompose.compose B M hm a' a x ca' cx);[|exact ax].
   exact(RelativeCardCompose.inverse B M hm a a' ca ca' aa).
 - exact(restricted b b' f x y cx cy xb yb m h).
Qed.
End Objects.
Print Assumptions powers.
Print Assumptions restricted.
