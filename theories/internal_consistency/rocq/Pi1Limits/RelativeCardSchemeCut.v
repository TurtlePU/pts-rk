(** The actual bounded EA tower trace at natural a has endpoint V(a).
    The independent certificate interface is Hw's pair of original-EA
    derivations of the trace base and trace extension. *)
From Stdlib Require Import Lia.
From Hw Require Import Theories Syntax Hilbert TraceFormulas EAInterpretation HSetoidSemantics HInterpretation SuperexponentialCut HOrdinalSuperexponential.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardCore RelativeCardSets
 RelativeCardOrdinals RelativeCardInduction RelativeCardFiniteCore RelativeCardIdentity RelativeCardTerms
 RelativeCardZero RelativeCardCompose RelativeCardSchemeTerms RelativeCardSchemeTruth RelativeCardSchemeMatrix
 RelativeCardSchemeAxiom RelativeCardHilbert.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation N := (RelativeCardOrdinals.natural_core B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation V := (hs_hierarchy M).
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation empty_set := (RelativeCardOrdinals.empty_set B M).
Local Abbreviation next := (RelativeCardOrdinals.successor B M).
Local Abbreviation ext := (hs_extend M).
Local Abbreviation refl := (RelativeHLogic.refl B M hm).
Lemma nat_induction p v (wf:formula_wf TH p=true)
 (base:forall e,N e->empty_set e->reads(ext e v)p)
 (step:forall x y,N x->N y->next x y->reads(ext x v)p->reads(ext y v)p):
 forall a,N a->reads(ext a v)p.
Proof.
 intros a na. apply RelativeHLogic.stable;intro deny.
 apply(RelativeCardOrdinals.successor_core B M hm a na);intros[s [nxt ns]].
 assert(def:RelativeCardSets.definable B M (fun x=>reads(ext x v)p))by(exists p,v;split;[exact wf|reflexivity]).
 apply(RelativeCardSets.separation B M hm s _ (RelativeCardSets.definable_not B M _ def));intros[d cut].
 assert(ad:R a d)by(apply cut;split;[exact(RelativeCardOrdinals.self_in_successor B M hm a s nxt)|exact deny]).
 apply(RelativeCardInduction.regularity B M hm s d (fun x xd=>proj1(proj1(cut x)xd)) a ad).
 intros[y [yd minimal]];destruct(proj1(cut y)yd)as[ys bad].
 pose proof(RelativeCardFiniteCore.natural_member B M hm s y ns ys)as ny.
 pose proof(proj2(proj1 ns)y(or_introl ys))as view.
 apply RelativeHLogic.alternative in view;apply view;intros[pred|zero].
 - apply RelativeHLogic.existential in pred;apply pred;intros[x h].
   apply RelativeHLogic.conjunction in h as[_ succ];apply RelativeCardOrdinals.succ_read in succ.
   pose proof(RelativeCardOrdinals.self_in_successor B M hm x y succ)as xy.
   apply bad,(step x y (RelativeCardFiniteCore.natural_member B M hm y x ny xy)ny succ),RelativeHLogic.stable.
   intro fail;apply(minimal x xy),cut. split;[exact(proj1(proj1(proj1 ns)) y ys x xy)|exact fail].
 - exact(bad(base y ny zero)).
Qed.
Variable l r:hs_carrier M.
Variable cl:core l.
Variable cr:core r.
Variable apart:E l r->B.
Local Abbreviation holds := (RelativeCardSchemeTruth.holds B M l r).
Local Abbreviation valid := (RelativeCardSchemeTerms.valid B M).
Local Abbreviation calc := (RelativeCardSchemeTerms.calc B M l r).
Local Abbreviation sound := (RelativeCardHilbert.sound B M hm l r cl cr apart).
Local Abbreviation cref := (RelativeCardIdentity.reflexive B M hm).
Local Abbreviation eqc := (RelativeCardZero.equivalent B M).
Local Abbreviation sub := (RelativeCardSchemeTruth.substitution B M hm l r cl cr apart).
Local Abbreviation full := (RelativeCardCore.natural_in_core B M hm).
Local Abbreviation inside := (RelativeCardSchemeTerms.in_core B M hm l r cl cr).
Local Abbreviation tower := (bounded_tower_formula(Var 0)(Var 1)).
Definition slots a i := match i with 0=>a|1=>V a|2=>l|_=>r end.
Lemma legal a (na:N a):valid(slots a).
Proof. intros[|[|[|i]]];[apply full,na|exact(RelativeCardCore.hierarchy_core B M hm a(full a na))|exact cl|exact cr]. Qed.
Lemma body a (na:N a):
 reads(ext a(ext l(fun _=>r))) hse_tower_body <-> holds(slots a)tower.
Proof.
 unfold hse_tower_body;rewrite RelativeHLogic.substitution.
 exact(RelativeCardSchemeMatrix.bounded_matrix B M hm l r cl cr apart tower
  (bounded_tower_formula_bounded _ _)(bounded_tower_formula_language (Var 0)(Var 1) eq_refl eq_refl)
  (Var 2)(Var 3)(slots a)(legal a na)eq_refl eq_refl).
Qed.
Variable certificates:hse_tower_certificates.
Lemma zero_row e (ne:N e)(ez:empty_set e):holds(slots e)tower.
Proof.
 assert(agree:RelativeCardSchemeTerms.agrees B M l r hse_zero_subst (slots e)(slots e)).
 { intros[|[|i]]z row.
   - exact(proj2(RelativeCardZero.empty_equiv B M z e ez)row).
   - exact(proj2(RelativeCardZero.empty_equiv B M z (V e)(RelativeCardFiniteCore.level_empty B M hm e ez))row).
   - apply(RelativeCardIdentity.from_equality B M hm z (slots e(S(S i)))
     (inside(slots e)(Var(S(S i)))z(legal e ne)row));exact(RelativeHLogic.sym B M hm _ _ row). }
 apply(proj1(sub tower hse_zero_subst (slots e)(slots e)(legal e ne)(legal e ne)agree)).
 rewrite bounded_tower_formula_subst. exact(sound _ (hse_tower_zero certificates) (slots e)(legal e ne)).
Qed.
Lemma step_row a b (na:N a)(nb:N b)(ab:next a b)(old:holds(slots a)tower):holds(slots b)tower.
Proof.
 assert(agree:RelativeCardSchemeTerms.agrees B M l r hse_step_subst (slots a)(slots b)).
 { intros[|[|i]] z row.
   - apply(RelativeCardIdentity.from_equality B M hm z b(inside(slots a)(succ(Var 0))z(legal a na)row)).
     exact(RelativeCardSchemeMatrix.unique B M hm l r (succ(Var 0))(slots a)z b row
       (RelativeR.unit _ _ (ex_intro _ a (conj(refl a) ab)))).
   - apply(RelativeCardIdentity.from_equality B M hm z (V b)(inside(slots a)(exp2(Var 1))z(legal a na)row)).
     exact(RelativeCardSchemeMatrix.unique B M hm l r (exp2(Var 1))(slots a)z (V b)row
       (RelativeR.unit _ _ (ex_intro _ (V a)(conj(refl(V a))(RelativeCardFiniteCore.level_successor B M hm a b ab))))).
   - apply(RelativeCardIdentity.from_equality B M hm z (slots b(S(S i)))(inside(slots a)(Var(S(S i)))z(legal a na)row)).
     destruct i;exact(RelativeHLogic.sym B M hm _ _ row). }
 apply(proj1(sub tower hse_step_subst (slots a)(slots b)(legal a na)(legal b nb)agree)).
 rewrite bounded_tower_formula_subst.
 exact(sound _ (hse_tower_step certificates) (slots a)(legal a na) old).
Qed.
Theorem coded a (na:N a):holds(slots a)tower.
Proof.
 apply(proj1(body a na)).
 apply(nat_induction hse_tower_body (ext l(fun _=>r)) hse_tower_body_language);try exact na.
 - intros e ne ez;apply(proj2(body e ne)),zero_row;assumption.
 - intros x y nx ny succ h;apply(proj2(body y ny)),(step_row x y nx ny succ),(proj1(body x nx)),h.
Qed.
Lemma two_slots p (sc:scoped 2 p=true)v w(vv:valid v)(vw:valid w)(at0:v 0=w 0)(at1:v 1=w 1):
 holds v p <-> holds w p.
Proof.
 pose(f:=fun i=>match i with 0=>0|1=>1|_=>0 end).
 assert(id:ren f p=p).
 { rewrite ren_as_subst. transitivity(subst Var p);[|apply subst_id].
   apply(subst_ext_scoped 2);[|exact sc]. intros[|[|i]] hi;try reflexivity.
   lia. }
 pose(z:=fun i=>v(f i)). assert(vz:valid z)by(intro i;apply vv).
 transitivity(holds z p).
 - rewrite <-id at 1;apply RelativeCardSchemeTruth.renaming;try assumption;intro i;apply cref,vv.
 - rewrite <-id at 2;symmetry;apply RelativeCardSchemeTruth.renaming;try assumption.
   intros[|[|i]];unfold z,f;cbn;rewrite <-?at0,<-?at1;apply cref,vv.
Qed.
Theorem single v (vv:valid v)(na:N(v 0)):holds v (superexp_cut_formula(Var 0)).
Proof.
 set(a:=v 0). pose proof(RelativeCardCore.hierarchy_core B M hm a (full a na))as cv.
 intros none;apply(none (V a)cv).
 change(holds(ext(V a)v)(bounded_tower_formula(Var 1)(Var 0))).
 assert(swap:ren hse_swap_two tower=bounded_tower_formula(Var 1)(Var 0))by(rewrite bounded_tower_formula_ren;reflexivity).
 rewrite <-swap. pose(w:=fun i=>ext(V a)v(hse_swap_two i)).
 assert(vw:valid w)by(intro i;apply(RelativeCardSchemeTerms.extended B M v (V a)cv vv)).
 apply(proj2(RelativeCardSchemeTruth.renaming B M hm l r cl cr apart tower hse_swap_two (ext(V a)v)w
  (RelativeCardSchemeTerms.extended B M v (V a)cv vv)vw (fun i=>cref(w i)(vw i)))).
 apply(proj1(two_slots tower (bounded_tower_formula_scoped 2 (Var 0)(Var 1)eq_refl eq_refl)
  (slots a)w (legal a na)vw eq_refl eq_refl)),coded,na.
Qed.
Theorem doubled v (vv:valid v) a (na:N a)
 (sum:RelativeCardTerms.binary B M l r 0 a a (v 0)):
 holds v (double_superexp_cut_formula(Var 0)).
Proof.
 pose(w:=ext a v);pose proof(RelativeCardSchemeTerms.extended B M v a (full a na)vv)as vw.
 intros none;apply(none a (full a na)).
 apply RelativeCardSchemeAxiom.conjunct;split.
 - change((holds w (Eq(Var 1)(add(Var 0)(Var 0)))->B)->holds w (Eq(Var 1)(succ(add(Var 0)(Var 0))))).
   intro no;apply(RelativeCardSchemeTruth.stable B M l r _ w);intro reject;apply no.
   apply RelativeR.unit;exists(v 0),(v 0);split;[apply refl|split;[|apply cref,vv]].
   apply RelativeR.unit;exists a,a;split;[apply refl|split;[apply refl|exact sum]].
 - exact(single w vw na).
Qed.
End Objects.
Print Assumptions nat_induction.
Print Assumptions coded.
Print Assumptions single.
Print Assumptions doubled.
