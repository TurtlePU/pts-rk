(** Relative Separation for deleting/inserting a point inside a known bound. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics HSetoidCardinalRelations HCardinalBoundedFormulas.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets RelativeCardCore
 RelativeCardOrdinals RelativeCardPairs RelativeCardTables RelativeCardTerms RelativeCardValues RelativeCardZero
 RelativeCardIdentity RelativeCardOrdered RelativeCardMaps RelativeCardInduction RelativeCardCompose RelativeCardLanguage RelativeCardPoint RelativeCardExtend RelativeCardSum.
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

Local Abbreviation join := (RelativeCardPoint.adjoin B M).
Definition cut a u d := forall x,R x d <-> R x a /\ (E x u->B).
Lemma remove a u (ca:core a):J(exists d,core d /\ cut a u d).
Proof.
 apply(RelativeCardCore.comprehension B M hm a (fun x=>E x u->B) ca).
 exists (Not(Eq(Var 0)(Var 1))),(fun _=>u);split;reflexivity.
Qed.
Lemma no_removed a u d (del:cut a u d):R u d->B.
Proof. intro ud;exact(proj2(proj1(del u)ud)(refl u)). Qed.
Lemma restore a u d (del:cut a u d)(ua:R u a):join d u a.
Proof.
 intro x;split.
 - intros xa deny. apply deny;left;apply del;split;[exact xa|]. intro xu. apply deny;now right.
 - intros row no;apply row;intros [xd|xu].
   + exact(proj1(proj1(del x)xd)no).
   + exact(proj2(RelativeHLogic.mem_congr B M hm x u a a xu(refl a))ua no).
Qed.
Lemma inside a u s x d (ad:join a u s)(xs:sub x s)(del:cut x u d):sub d a.
Proof.
 intros z zd no. destruct(proj1(del z)zd)as [zx ne].
 apply(proj1(ad z)(xs z zx));intros [za|zu];[exact(za no)|exact(ne zu)].
Qed.
Lemma insert x u s (cs:core s)(xs:sub x s)(us:R u s):J(exists y,core y /\ sub y s /\ join x u y).
Proof.
 intro no. assert(def:RelativeCardSets.definable B M (fun z=>J(R z x \/ E z u))).
 { exists (Or(mem(Var 0)(Var 1))(Eq(Var 0)(Var 2))),(fun i=>match i with 0=>x|_=>u end).
   split;[reflexivity|intro z;apply RelativeHLogic.alternative]. }
 apply(RelativeCardCore.comprehension B M hm s _ cs def);intros [y [cy spec]];apply no;exists y;split;[exact cy|].
 split;[intros z zy;exact(proj1(proj1(spec z)zy))|]. intro z;rewrite(spec z);split;[tauto|].
 intro h;split;[|exact h];intro deny;apply h;intros [zx|zu];[exact(xs z zx deny)|exact(proj2(RelativeHLogic.mem_congr B M hm z u s s zu(refl s))us deny)].
Qed.
Lemma unique a u x y (jx:join a u x)(jy:join a u y):E x y.
Proof. apply RelativeCardSets.extensional;[exact hm|intro z;exact(iff_trans(jx z)(iff_sym(jy z)))]. Qed.
Lemma cancel a b u x (fa:R u a->B)(fb:R u b->B)(ja:join a u x)(jb:join b u x):E a b.
Proof.
 apply RelativeCardSets.extensional;[exact hm|]. intro z;split;intros rz no.
 - apply(proj1(jb z)(RelativeCardPoint.old B M a u x ja z rz));intros [zb|zu];[exact(zb no)|exact(RelativeCardPoint.absent B M hm a u fa z rz zu)].
 - apply(proj1(ja z)(RelativeCardPoint.old B M b u x jb z rz));intros [za|zu];[exact(za no)|exact(RelativeCardPoint.absent B M hm b u fb z rz zu)].
Qed.
End Objects.
Print Assumptions restore.
Print Assumptions insert.
