(** If d is finite, listing each t in d together with t union {u}
    gives an internally finite image. All parameterized sets used below
    are instances of first-order Separation. *)
From Stdlib Require Import Lists.List.
Import ListNotations.
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics HSetoidFiniteSets.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets
 RelativeCardOrdinals RelativeCardCore RelativeCardPairs RelativeCardFresh RelativeCardAdjoin.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation finite := (RelativeCardAdjoin.finite B M).
Local Abbreviation empty := (RelativeCardOrdinals.empty_set B M).
Local Abbreviation join := (RelativeCardAdjoin.join B M).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation tm := (hs_term_denote M).
Local Abbreviation refl := (RelativeHLogic.refl B M hm).
Local Abbreviation sym := (RelativeHLogic.sym B M hm).
Local Abbreviation transfer := (RelativeCardOrdinals.transfer B M hm).
Definition expansion d u z := J(R z d \/ exists w,R w d /\ join w u z).
Definition image d u h := forall z,R z h <-> expansion d u z.
Definition expansion_template :=
 Or(mem(Var 0)(Var 1))(Ex(And(mem(Var 0)(Var 2))(hcs_adjoin_formula(Var 0)(Var 3)(Var 1)))).
Definition expansion_formula z d u := h_instance expansion_template [z;d;u].
Lemma expansion_read v z d u : reads v (expansion_formula z d u) <-> expansion (tm v d)(tm v u)(tm v z).
Proof.
 unfold expansion_formula,h_instance. rewrite RelativeHLogic.substitution. unfold expansion_template,expansion.
 rewrite RelativeHLogic.alternative.
 split;intros h no;apply h;intros[member|witness];[apply no;now left| |apply no;now left|].
 - apply RelativeHLogic.existential in witness;apply witness;intros[w hh]. rewrite RelativeHLogic.conjunction,RelativeCardAdjoin.adjoin_read in hh.
   apply no;right;exists w;exact hh.
 - apply no;right;apply RelativeHLogic.existential,RelativeR.unit;destruct witness as[w hh];exists w.
   rewrite RelativeHLogic.conjunction,RelativeCardAdjoin.adjoin_read;exact hh.
Qed.
Lemma expand_def d u : RelativeCardSets.definable B M (expansion d u).
Proof. exists expansion_template,(fun i=>match i with 0=>d|_=>u end);split;[reflexivity|].
 intro z;exact(expansion_read (fun i=>match i with 0=>z|1=>d|_=>u end)(Var 0)(Var 1)(Var 2)).
Qed.
Lemma image_def u : RelativeCardSets.definable B M (fun d=>forall h,image d u h->finite h).
Proof.
 exists(All(Imp(All(Iff(mem(Var 0)(Var 1))(expansion_formula(Var 0)(Var 2)(Var 3))))
   (hcs_finite_formula(Var 0)))),(fun _=>u);split;[reflexivity|].
 intro d;split;intros law h spec.
 - apply(proj1(RelativeCardAdjoin.finite_at B M (hs_extend M h(hs_extend M d(fun _=>u))) (Var 0))),law.
   intro z;apply RelativeCardPairs.iff_read. rewrite expansion_read. apply spec.
 - apply RelativeCardAdjoin.finite_at,law. intro z;specialize(spec z).
   apply RelativeCardPairs.iff_read in spec. rewrite expansion_read in spec;exact spec.
Qed.
Lemma move_join x x' u y y' (ex:E x x')(ey:E y y') (j:join x u y):join x' u y'.
Proof.
 intro z. pose proof(RelativeHLogic.mem_congr B M hm z z y y' (refl z)ey)as same.
 pose proof(RelativeHLogic.mem_congr B M hm z z x x' (refl z)ex)as src.
 transitivity (R z y);[symmetry;exact same|]. transitivity (J(R z x \/ E z u));[apply j|]. apply RelativeR.congr;tauto.
Qed.
Lemma expand_step d v c u t (j:join d v c)(point:join v u t) z :
 expansion c u z <-> J(expansion d u z \/ E z v \/ E z t).
Proof.
 split;intros old no;apply old.
 - intros[zc|[w [wc wz]]].
   + apply(proj1(j z)zc);intros[zd|zv];apply no;[left;apply RelativeR.unit;now left|now right;left].
   + apply(proj1(j w)wc);intros[wd|wv];apply no.
     * left;apply RelativeR.unit;right;now exists w.
     * right;right;exact(RelativeCardAdjoin.join_unique B M hm v u z t (move_join w v u z z wv (refl z)wz)point).
 - intros[prev|[zv|zt]].
   + apply prev;intros[zd|[w [wd wz]]];apply no.
     * left;apply j,RelativeR.unit;now left.
     * right;exists w;split;[apply j,RelativeR.unit;now left|exact wz].
   + apply no;left;apply j,RelativeR.unit;now right.
   + apply no;right;exists v;split;[apply j,RelativeR.unit;right;apply refl|].
     exact(move_join v v u t z (refl v)(sym z t zt)point).
Qed.
Lemma restricted_join x u a (xa:RelativeCardSets.included B M x a)(ua:R u a) :
 J(exists y,join x u y).
Proof.
 intro no. apply(RelativeCardSets.separation B M hm a (fun z=>J(R z x \/ E z u))).
 - exists(Or(mem(Var 0)(Var 1))(Eq(Var 0)(Var 2))),(fun i=>match i with 0=>x|_=>u end).
   split;[reflexivity|intro z;apply RelativeHLogic.alternative].
 - intros[y sy]. apply no;exists y;intro z;rewrite sy;split;[tauto|].
   intro h;split;[|exact h]. intro bad;apply h;intros[zx|zu];[exact(xa z zx bad)|exact(proj2(transfer z u a zu)ua bad)].
Qed.
Theorem finite_image p u (cp:core p)(cu:core u)(fp:finite p) :
 forall h,image p u h -> finite h.
Proof.
 apply(RelativeCardAdjoin.eliminate B M hm p cp fp _ (image_def u)).
 - intros e he h im. apply RelativeCardAdjoin.empty_finite. intros z zh.
   apply(proj1(im z)zh);intros[ze|[w [we _]]];[exact(he z ze)|exact(he w we)].
 - intros d v c dp vp dc ih h im. intros family base step no.
   pose proof(RelativeCardCore.member_core B M hm v p vp cp)as cv.
   apply(RelativeCardAdjoin.join_exists B M hm v u cv cu);intros[t [_ pt]].
   pose proof(expand_step d v c u t dc pt)as expand.
   apply(RelativeCardSets.separation B M hm h _ (expand_def d u));intros[h0 cut].
   assert(part:image d u h0).
   { intro z;rewrite cut. split;[tauto|]. intro zd;split;[|exact zd].
     apply im,expand,RelativeR.unit;now left. }
   assert(vh:R v h)by(apply im,expand,RelativeR.unit;right;left;apply refl).
   assert(th:R t h)by(apply im,expand,RelativeR.unit;right;right;apply refl).
   assert(inc:RelativeCardSets.included B M h0 h)by(intros z zh;exact(proj1(proj1(cut z)zh))).
   apply(restricted_join h0 v h inc vh);intros[h1 plus].
   assert(last:join h1 t h).
   { intro z;transitivity (J(expansion d u z \/ E z v \/ E z t));[exact(iff_trans (im z)(expand z))|];split;intros cases bad;apply cases.
     - intros[zd|[zv|zt]];apply bad;[left;apply plus,RelativeR.unit;left;apply part,zd|left;apply plus,RelativeR.unit;now right|now right].
     - intros[z1|zt];[|apply bad;now right;right]. apply(proj1(plus z)z1);intros[z0|zv];apply bad;
       [left;apply part,z0|now right;left]. }
   exact(RelativeCardAdjoin.join_finite B M hm h1 t h
     (RelativeCardAdjoin.join_finite B M hm h0 v h1 (ih h0 part)plus)last family base step no).
Qed.
End Objects.
Print Assumptions finite_image.
