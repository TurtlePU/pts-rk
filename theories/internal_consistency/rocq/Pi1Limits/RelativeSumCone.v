(** Downward coverage for the cardinal of a sum of two naturals. The
    output cardinal need not itself have a natural ordinal representative. *)
From Hw Require Import Theories Syntax HSetoidSemantics.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery
 RelativeCardSets RelativeCardCore RelativeCardZero RelativeCardTables RelativeCardTerms
 RelativeCardOrdinals RelativeCardOrdinalTests RelativeCardOrdinalWitness RelativeCardSum
 RelativeCardIdentity RelativeCardImage RelativeCardCompose RelativeSumFibers.
Unset Implicit Arguments.

Section Cone.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation sub := (RelativeCardSets.included B M).
Local Abbreviation N := (RelativeCardOrdinals.natural_core B M).
Local Abbreviation leO := (RelativeCardOrdinalTests.ordinal_le B M).
Local Abbreviation eqc := (RelativeCardZero.equivalent B M).
Local Abbreviation low := (RelativeCardZero.below B M).
Local Abbreviation sum := (RelativeCardSum.sum B M).
Local Abbreviation refl := (RelativeCardIdentity.reflexive B M hm).
Local Abbreviation core_at := (RelativeCardCore.natural_in_core B M hm).
Variables l r:hs_carrier M.
Definition represented a b c := J(exists p,core p /\ sum l r a b p /\ eqc c p).
Lemma literal a b c (cc:core c)(row:RelativeCardTerms.binary B M l r 0 a b c):represented a b c.
Proof. apply RelativeR.unit;exists c;auto using refl. Qed.
Lemma subset_below a b (ca:core a)(small:sub a b):low a b.
Proof. apply RelativeR.unit;exists a;auto using refl. Qed.
Variables (cl:core l)(cr:core r)(apart:E l r->B).

Theorem coverage a b c x (na:N a)(nb:N b)(cc:core c)(cx:core x)
 (parent:represented a b c)(below:low x c):
 J(exists u v,N u /\ N v /\ leO u a /\ leO v b /\ represented u v x).
Proof.
 intro deny;apply parent;intros[p [cp [root eq]]].
 pose proof(RelativeCardImage.order B M hm x c x p cx cx cc cp (refl x cx) eq below)as xp.
 apply xp;intros[s [small xs]].
 pose proof(RelativeCardCore.subset_core B M hm s p small cp)as cs.
 apply(RelativeSumFibers.split_subset B M hm l r a b p s (core_at a na)(core_at b nb) root small).
 intros[i [j [ci [cj [ia [jb parts]]]]]].
 apply(RelativeCardOrdinalWitness.downward B M hm i a ci na (subset_below i a ci ia)).
 intros[u [nu [ua iu]]].
 apply(RelativeCardOrdinalWitness.downward B M hm j b cj nb (subset_below j b cj jb)).
 intros[v [nv [vb jv]]].
 apply(RelativeCardTables.coproduct B M hm l r u v cl cr (core_at u nu)(core_at v nv)).
 intros[q [cq row]].
 pose proof(RelativeCardSum.congruent B M hm l r i j s u v q cl cr ci cj cs (core_at u nu)(core_at v nv)cq
   apart parts row iu jv)as sq.
 apply deny;exists u,v;split;[exact nu|];split;[exact nv|];split;[exact ua|];split;[exact vb|].
 apply RelativeR.unit;exists q;split;[exact cq|];split;[exact row|exact(RelativeCardCompose.compose B M hm x s q cx cq xs sq)].
Qed.
Theorem subpair a b c u v (na:N a)(nb:N b)(cc:core c)(parent:represented a b c)
 (ua:leO u a)(vb:leO v b):
 J(exists x,core x /\ low x c /\ represented u v x).
Proof.
 pose proof(RelativeCardOrdinalWitness.segment_natural B M hm u a na ua)as nu.
 pose proof(RelativeCardOrdinalWitness.segment_natural B M hm v b nb vb)as nv.
 intro deny;apply parent;intros[p [cp [root eq]]].
 apply(RelativeCardTables.coproduct B M hm l r u v cl cr (core_at u nu)(core_at v nv));intros[x [cx row]].
 assert(small:sub x p).
 { apply(RelativeSumFibers.subset_sum B M l r a b p u v x root row).
   - intros z zu;exact(RelativeCardOrdinalTests.member_of_segment B M hm z u a na zu ua).
   - intros z zv;exact(RelativeCardOrdinalTests.member_of_segment B M hm z v b nb zv vb). }
 apply deny;exists x;split;[exact cx|];split;[|exact(literal u v x cx row)].
 exact(RelativeCardImage.order B M hm x p x c cx cx cp cc (refl x cx)
   (RelativeCardCompose.inverse B M hm c p cc cp eq)(subset_below x p cx small)).
Qed.
End Cone.
Print Assumptions coverage.
Print Assumptions subpair.
