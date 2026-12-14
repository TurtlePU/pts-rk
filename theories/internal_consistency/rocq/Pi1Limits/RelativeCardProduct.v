(** Cartesian products distribute over a one-point extension. *)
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

Definition product a b p := forall z,R z p <-> RelativeCardTables.rectangle B M a b z.
Lemma typed a b p x y z (prod:product a b p)(row:R z p)(op:ordered x y z):R x a /\ R y b.
Proof.
 split;intro no;apply(proj1(prod z)row);intros [i [j [ia [jb ij]]]];
 destruct(RelativeCardOrdered.coordinates B M hm i j x y z ij op) as [ix jy].
 - exact(proj1(RelativeHLogic.mem_congr B M hm i x a a ix(refl a))ia no).
 - exact(proj1(RelativeHLogic.mem_congr B M hm j y b b jy(refl b))jb no).
Qed.
Theorem next l r a b sb p q c (cl:core l)(cr:core r)(ca:core a)(cb:core b)(cp:core p)(cq:core q)(cc:core c)
 (apart:E l r->B)(sb':succ b sb)(before:product a b p)(after:product a sb q)(plus:RelativeCardSum.sum B M l r p a c):eqc q c.
Proof.
 apply RelativeHLogic.stable;intro no;apply(RelativeCardSum.copy_exists B M hm b a cb ca);intros [t [ct slice]].
 apply no,(RelativeCardSum.union_sum B M hm l r p t q p a c cl cr cp ca cq cc apart);try assumption.
 - intro z;split.
   + intros zq deny;apply(proj1(after z)zq);intros [x [y [xa [ys op]]]].
     apply(proj1(sb' y)ys);intros [yb|yb];apply deny.
     * right;apply slice,RelativeR.unit;exists x;split;[exact xa|].
       exact(RelativeCardOrdered.move B M hm x y z x b z(refl x)yb(refl z)op).
     * left;apply before,RelativeR.unit;exists x,y;auto.
   + intro hits;apply after;intro deny;apply hits;intros [zp|zt].
     * apply(proj1(before z)zp);intros [x [y [xa [yb op]]]];apply deny;exists x,y;split;[exact xa|].
       split;[apply sb',RelativeR.unit;now right|exact op].
     * apply(proj1(slice z)zt);intros [x [xa op]];apply deny;exists x,b;split;[exact xa|].
       split;[apply sb',RelativeR.unit;left;apply refl|exact op].
 - intros z zp zt. apply(proj1(slice z)zt);intros [x [_ pair]].
   exact(RelativeCardPoint.apart B M hm b (proj2(typed a b p x b z before zp pair))).
 - apply RelativeCardIdentity.reflexive;assumption.
 - exact(RelativeCardCompose.copy B M hm b a t cb ca ct slice).
Qed.
Definition mapping f g x y := J(exists a b c d,
 ordered a b x /\ ordered c d y /\ edge f a c /\ edge g b d).
Lemma mapping_def f g : df(mapping f g).
Proof.
 apply RelativeCardLanguage.two.
 let ex4 := constr:(fun (v:hs_valuation M)=>J(exists d,
    ordered(v 2)(v 1)(v 3) /\ ordered(v 0)d(v 4) /\ edge f(v 2)(v 0) /\ edge g(v 1)d)) in
 assert(inner:RelativeCardLanguage.coded B M ex4).
 { apply (RelativeCardLanguage.some B M (fun v=>ordered(v 3)(v 2)(v 4) /\ ordered(v 1)(v 0)(v 5) /\ edge f(v 3)(v 1) /\ edge g(v 2)(v 0))).
   repeat apply RelativeCardLanguage.both.
   - apply(RelativeCardLanguage.at_pair B M(inl 3)(inl 2)(inl 4)).
   - apply(RelativeCardLanguage.at_pair B M(inl 1)(inl 0)(inl 5)).
   - apply(RelativeCardLanguage.at_relation B M _ (RelativeCardCompose.edge_def B M f)(inl 3)(inl 1)).
   - apply(RelativeCardLanguage.at_relation B M _ (RelativeCardCompose.edge_def B M g)(inl 2)(inl 0)). }
 pose proof(RelativeCardLanguage.some B M _ (RelativeCardLanguage.some B M _ (RelativeCardLanguage.some B M _ inner))) as c.
 destruct c as [p [s [wf read]]]. exists p,s;split;[exact wf|]. intro v;rewrite read.
 cbn [hs_extend]. split;intros h no;apply h.
 - intros [a ha];apply ha;intros [b hb];apply hb;intros [c hc];apply hc;intros [d row];apply no;exists a,b,c,d;exact row.
 - intros [a [b [c [d row]]]];apply no;exists a;apply RelativeR.unit;exists b;apply RelativeR.unit;exists c;apply RelativeR.unit;exists d;exact row.
Qed.
Theorem congruent a b c d p q (ca:core a)(cb:core b)(cc:core c)(cd:core d)(cp:core p)(cq:core q)
 (hp:product a b p)(hq:product c d q)(ac:eqc a c)(bd:eqc b d):eqc p q.
Proof.
 apply RelativeHLogic.stable;intro no;apply(RelativeCardMaps.read B M a c ac);intros [f [ft fb fu fi]].
 apply(RelativeCardMaps.read B M b d bd);intros [g [gt gb gu gi]].
 apply no,(RelativeCardMaps.realize B M hm p q _ cp cq (mapping_def f g));constructor.
 - intros x xp deny;apply(proj1(hp x)xp);intros [i [j [ia [jb ij]]]].
   apply(ft i ia);intros [k [kc ik]];apply(gt j jb);intros [l [ld jl]].
   apply(RelativeCardPairs.ordered_exists B M hm k l(RelativeCardCore.member_core B M hm k c kc cc)(RelativeCardCore.member_core B M hm l d ld cd)).
   intros [y [_ kl]];apply deny;exists y;split;[apply hq,RelativeR.unit;exists k,l;auto|apply RelativeR.unit;exists i,j,k,l;auto].
 - intros y yq deny;apply(proj1(hq y)yq);intros [k [l [kc [ld kl]]]].
   apply(fb k kc);intros [i [ia ik]];apply(gb l ld);intros [j [jb jl]].
   apply(RelativeCardPairs.ordered_exists B M hm i j(RelativeCardCore.member_core B M hm i a ia ca)(RelativeCardCore.member_core B M hm j b jb cb)).
   intros [x [_ ij]];apply deny;exists x;split;[apply hp,RelativeR.unit;exists i,j;auto|apply RelativeR.unit;exists i,j,k,l;auto].
 - intros x y z xp yq zq m n deny;apply m;intros [i [j [k [l [ij [kl [ik jl]]]]]]].
   apply n;intros [u [v [s [t [uv [st [us vt]]]]]]].
   destruct(RelativeCardOrdered.coordinates B M hm i j u v x ij uv)as [iu jv].
   destruct(typed a b p u v x hp xp uv)as [ua vb],(typed c d q k l y hq yq kl)as [kc ld],(typed c d q s t z hq zq st)as [sc td].
   pose proof(fu u k s ua kc sc (RelativeCardCompose.edge_move B M hm f i k u k iu(refl k)ik)us)as ks.
   pose proof(gu v l t vb ld td (RelativeCardCompose.edge_move B M hm g j l v l jv(refl l)jl)vt)as lt'.
   exact(RelativeCardOrdered.unique B M hm s t y z (RelativeCardOrdered.move B M hm k l y s t y ks lt'(refl y)kl)st deny).
 - intros x y z xp yp zq m n deny;apply m;intros [i [j [k [l [ij [kl [ik jl]]]]]]].
   apply n;intros [u [v [s [t [uv [st [us vt]]]]]]].
   destruct(RelativeCardOrdered.coordinates B M hm k l s t z kl st)as [ks lt'].
   destruct(typed a b p i j x hp xp ij)as [ia jb],(typed a b p u v y hp yp uv)as [ua vb],(typed c d q s t z hq zq st)as [sc td].
   pose proof(fi i u s ia ua sc (RelativeCardCompose.edge_move B M hm f i k i s(refl i)ks ik)us)as iu.
   pose proof(gi j v t jb vb td (RelativeCardCompose.edge_move B M hm g j l j t(refl j)lt' jl)vt)as jv.
   exact(RelativeCardOrdered.unique B M hm u v x y (RelativeCardOrdered.move B M hm i j x u v x iu jv(refl x)ij)uv deny).
Qed.
End Objects.
Print Assumptions next.
Print Assumptions congruent.
