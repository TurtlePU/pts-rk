(** The original Hilbert equality, congruence and quantifier rules,
    evaluated in the rank core under the same answer proposition. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics HSetoidCardinalRelations HCardinalBoundedFormulas.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets RelativeCardCore
 RelativeCardOrdinals RelativeCardPairs RelativeCardTables RelativeCardTerms RelativeCardValues RelativeCardZero
 RelativeCardIdentity RelativeCardOrdered RelativeCardMaps RelativeCardInduction RelativeCardCompose RelativeCardLanguage RelativeCardPoint RelativeCardExtend RelativeCardSum RelativeCardSplit RelativeCardProduct RelativeCardPower RelativeCardOrder RelativeCardImage RelativeCardBase RelativeCardAtoms RelativeCardAxioms RelativeCardSchemeTerms RelativeCardSchemeTruth.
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
Variables l r:X.
Variable cl:core l. Variable cr:core r. Variable apart:E l r->B.
Local Abbreviation ext := (hs_extend M).
Local Abbreviation valid := (RelativeCardSchemeTerms.valid B M).
Local Abbreviation calc := (RelativeCardSchemeTerms.calc B M l r).
Local Abbreviation holds := (RelativeCardSchemeTruth.holds B M l r).
Local Abbreviation atom := (RelativeCardSchemeTruth.atom B M l r).
Local Abbreviation rel := (RelativeCardSchemeTruth.relation B M).
Local Abbreviation get := (RelativeCardSchemeTerms.total B M hm l r cl cr).
Local Abbreviation cref := (RelativeCardIdentity.reflexive B M hm).
Local Abbreviation inside := (RelativeCardSchemeTerms.in_core B M hm l r cl cr).
Local Abbreviation inv := (RelativeCardCompose.inverse B M hm).
Local Abbreviation comp := (RelativeCardCompose.compose B M hm).
Local Abbreviation extended := (RelativeCardSchemeTerms.extended B M).
Local Abbreviation sem_sub := (RelativeCardSchemeTruth.substitution B M hm l r cl cr apart).
Local Abbreviation ren_sem := (RelativeCardSchemeTruth.renaming B M hm l r cl cr apart).
Local Abbreviation agree := (RelativeCardSchemeTerms.agrees B M l r).
Local Abbreviation stable := (RelativeCardSchemeTruth.stable B M l r).

Lemma identical v (vv:valid v):agree Var v v.
Proof. apply(RelativeCardSchemeTruth.variables B M hm l r cl cr (fun i=>i) v v vv vv).
 intro i;exact(cref(v i)(vv i)). Qed.
Lemma unique t v (vv:valid v) x y (vx:calc v t x)(vy:calc v t y):eqc x y.
Proof.
 pose proof(RelativeCardSchemeTerms.substitution B M hm l r cl cr apart t Var v v vv vv(identical v vv)x y)as h.
 rewrite subst_term_id in h. exact(h vx vy).
Qed.
Lemma at_values ord v (vv:valid v) a b x y (ax:calc v a x)(by_:calc v b y):
 atom ord v a b <-> rel ord x y.
Proof.
 split.
 - intro row. assert(impl:J(rel ord x y)).
   { intro deny;apply row;intros [i [j [ai [bj cmp]]]]. apply deny.
     exact(RelativeCardSchemeTruth.move_test B M hm ord i j x y (inside v a i vv ai)(inside v b j vv bj)
       (inside v a x vv ax)(inside v b y vv by_)(unique a v vv i x ai ax)(unique b v vv j y bj by_)cmp). }
   destruct ord;[intros deny;apply impl;intro yes;exact(yes deny)|apply RelativeHLogic.stable,impl].
 - intro cmp;apply RelativeR.unit;exists x,y;auto.
Qed.
Lemma equiv_test v (vv:valid v) a b x y (ax:calc v a x)(by_:calc v b y):
 holds v(Eq a b)<->eqc x y.
Proof. exact(at_values false v vv a b x y ax by_). Qed.
Lemma iff_view v p q:holds v(Iff p q)<->(holds v p<->holds v q).
Proof.
 change ((((holds v p->holds v q)->(holds v q->holds v p)->B)->B)<->(holds v p<->holds v q)).
 split;[intro h;split;intro v';apply stable;intro deny;apply h;intros f g;[apply deny,f,v'|apply deny,g,v']|intros [f g] no;exact(no f g)].
Qed.
Lemma start v t (vv:valid v) x (vx:calc v t x):agree(single t)v(ext x v).
Proof. intros [|i] z row;[exact(unique t v vv z x row vx)|exact(identical v vv i z row)]. Qed.
Lemma instantiate v p t (vv:valid v)(all:holds v(All p)):holds v (subst0 t p).
Proof.
 apply stable;intro no;apply(get v t vv);intros [x [cx vx]]. apply no.
 apply(proj2(sem_sub p (single t)v(ext x v)vv(extended v x cx vv)(start v t vv x vx))),all,cx.
Qed.
Lemma eq_refl v t (vv:valid v):holds v(Eq t t).
Proof. intro no;apply(get v t vv);intros [x [cx vx]];apply no;exists x,x;split;[exact vx|];split;[exact vx|exact(cref x cx)]. Qed.
Lemma euclid v a b c (vv:valid v):holds v(Eq a b)->holds v(Eq a c)->holds v(Eq b c).
Proof.
 intros first second no;apply first;intros [x [y [ax [by_ xy]]]];apply second;intros [u [z [au [cz uz]]]].
 apply no;exists y,z;split;[exact by_|];split;[exact cz|]. apply(comp y x z (inside v b y vv by_)(inside v c z vv cz)).
 - exact(inv x y (inside v a x vv ax)(inside v b y vv by_)xy).
 - exact(comp x u z (inside v a x vv ax)(inside v c z vv cz)(unique a v vv x u ax au)uz).
Qed.
Lemma subst_row s t v w (vv:valid v)(vw:valid w)(ok:agree s v w) x y:
 calc v(subst_term s t)x->calc w t y->eqc x y.
Proof. exact(RelativeCardSchemeTerms.substitution B M hm l r cl cr apart t s v w vv vw ok x y). Qed.
Lemma one_slot t v x (vv:valid v)(cx:core x)(hit:forall z,calc v t z->eqc z x):
 agree (single t) v (ext x v).
Proof. intros [|i] z h;[apply hit,h|exact(identical v vv i z h)]. Qed.
Definition two_slots a b i:=match i with 0=>a|1=>b|S(S n)=>Var n end.
Lemma two_agree v a b x y (vv:valid v)(ha:forall z,calc v a z->eqc z x)(hb:forall z,calc v b z->eqc z y):
 agree(two_slots a b)v(ext x(ext y v)).
Proof. intros [|[|i]] z h;[apply ha,h|apply hb,h|exact(identical v vv i z h)]. Qed.
Lemma paired_sub v a b c d t (vv:valid v)(first:holds v(Eq a b))(second:holds v(Eq c d)):
 holds v(Eq(subst_term(two_slots a c)t)(subst_term(two_slots b d)t)).
Proof.
 intro no;apply first;intros [x [y [ax [by_ xy]]]];apply second;intros [u [z [cu [dz uz]]]].
 pose(w:=ext y(ext z v)). pose proof(extended _ y (inside v b y vv by_) (extended _ z (inside v d z vv dz) vv))as vw.
 assert(leftok:agree(two_slots a c)v w).
 { apply two_agree;[exact vv| |];intros k h.
   - exact(comp k x y (inside v a k vv h)(inside v b y vv by_)(unique a v vv k x h ax)xy).
   - exact(comp k u z (inside v c k vv h)(inside v d z vv dz)(unique c v vv k u h cu)uz). }
 assert(rightok:agree(two_slots b d)v w).
 { apply two_agree;[exact vv|intros k h;exact(unique b v vv k y h by_)|intros k h;exact(unique d v vv k z h dz)]. }
 apply(get w t vw);intros [k [ck tk]]. apply(get v(subst_term(two_slots a c)t)vv);intros [i [ci ti]].
 apply(get v(subst_term(two_slots b d)t)vv);intros [j [cj tj]]. apply no;exists i,j;split;[exact ti|];split;[exact tj|].
 exact(comp i k j ci cj (subst_row _ t v w vv vw leftok i k ti tk)(inv j k cj ck(subst_row _ t v w vv vw rightok j k tj tk))).
Qed.
Lemma rel2 v f a b c d (vv:valid v)(first:holds v(Eq a b))(second:holds v(Eq c d)):
 holds v(Iff(Rel2 f a c)(Rel2 f b d)).
Proof.
 apply iff_view;destruct f;[|reflexivity]. assert(t:J(holds v(le a c)<->holds v(le b d))).
 { intro no;apply first;intros [x [y [ax [by_ xy]]]];apply second;intros [u [z [cu [dz uz]]]].
   apply no;change(atom true v a c <-> atom true v b d). rewrite(at_values true v vv a c x u ax cu),(at_values true v vv b d y z by_ dz).
   pose proof(inside v a x vv ax)as cx;pose proof(inside v b y vv by_)as cy;pose proof(inside v c u vv cu)as cu';pose proof(inside v d z vv dz)as cz.
   split;[exact(RelativeCardImage.order B M hm x u y z cx cy cu' cz xy uz)|exact(RelativeCardImage.order B M hm y z x u cy cx cz cu'(inv x y cx cy xy)(inv u z cu' cz uz))]. }
 split;intro h;apply stable;intro no;apply t;intros [f g];[apply no,f,h|apply no,g,h].
Qed.
End Objects.
Print Assumptions paired_sub.
Print Assumptions instantiate.
