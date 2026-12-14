(** Subsets and powersets of an internally finite core set are finite.
    Removing the newly adjoined point supplies the preimage of a subset. *)
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics HSetoidFiniteSets HSetoidCoreFinite.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets RelativeCardOrdinals
 RelativeCardCore RelativeCardTerms RelativeCardAdjoin RelativeCardFresh RelativeCardExpansion.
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
Local Abbreviation inc := (RelativeCardSets.included B M).
Local Abbreviation pow := (RelativeCardCore.power B M).
Local Abbreviation join := (RelativeCardAdjoin.join B M).
Local Abbreviation refl := (RelativeHLogic.refl B M hm).
Local Abbreviation transfer := (RelativeCardOrdinals.transfer B M hm).
Lemma finite_stable a : J(finite a)->finite a.
Proof. intros again c base step no;apply again;intro yes;exact(yes c base step no). Qed.
Lemma split_subset x u y c (adj:join x u y)(cy:inc c y):
 J(inc c x \/ exists d,inc d x /\ join d u c).
Proof.
 intro no. assert(uc:R u c).
 { intro deny. apply no;left;intros z zc bad. apply(proj1(adj z)(cy z zc)).
   intros[zx|zu];[exact(zx bad)|exact(proj1(transfer z u c zu)zc deny)]. }
 apply(RelativeCardSets.separation B M hm c (fun z=>E z u->B)).
 - exists(Not(Eq(Var 0)(Var 1))),(fun _=>u);split;reflexivity.
 - intros[d cut]. apply no;right;exists d;split.
   + intros z zd bad;destruct(proj1(cut z)zd)as[zc apart].
     apply(proj1(adj z)(cy z zc));intros[zx|zu];[exact(zx bad)|exact(apart zu)].
   + intro z;split;intros yes bad.
     * apply bad;left;apply cut;split;[exact yes|intro zu;apply bad;now right].
     * apply yes;intros[zd|zu];[exact(proj1(proj1(cut z)zd)bad)|exact(proj2(transfer z u c zu)uc bad)].
Qed.
Theorem finite_subset a (ca:core a)(fa:finite a):forall c,inc c a->finite c.
Proof.
 apply(RelativeCardAdjoin.eliminate B M hm a ca fa (fun x=>forall c,inc c x->finite c)).
 - exists hcs_finite_subset_property,(fun _=>a);split;[apply hcs_finite_subset_property_language|].
   intro x;split;intros law c sub.
   + exact(proj1(RelativeCardAdjoin.finite_at B M (hs_extend M c(hs_extend M x(fun _=>a)))(Var 0))(law c sub)).
   + apply RelativeCardAdjoin.finite_at,law,sub.
 - intros e he c ce;apply RelativeCardAdjoin.empty_finite;intros z zc;exact(he z (ce z zc)).
 - intros x u y xa ua adj ih c cy;apply finite_stable;intro deny.
   apply(split_subset x u y c adj cy);intros[cx|[d [dx dc]]];apply deny;
    [exact(ih c cx)|exact(RelativeCardAdjoin.join_finite B M hm d u c (ih d dx)dc)].
Qed.
Theorem finite_power a (ca:core a)(fa:finite a):forall q,pow a q->finite q.
Proof.
 apply(RelativeCardAdjoin.eliminate B M hm a ca fa (fun x=>forall q,pow x q->finite q)).
 - exists(All(Imp(h_pow_formula(Var 1)(Var 0))(hcs_finite_formula(Var 0)))),(fun _=>a).
   split;[reflexivity|]. intro x;split;intros law q power.
   + apply(proj1(RelativeCardAdjoin.finite_at B M (hs_extend M q(hs_extend M x(fun _=>a)))(Var 0))),law.
     apply RelativeCardTerms.power_read;exact power.
   + apply RelativeCardAdjoin.finite_at,law;apply RelativeCardTerms.power_read in power;exact power.
 - intros e he q power. apply(RelativeCardAdjoin.join_finite B M hm e e q (RelativeCardAdjoin.empty_finite B M e he)).
   intro z;split;intros yes bad.
   + apply bad;right;apply RelativeCardSets.extensional;[exact hm|intro w;split;[apply(proj1(power z)yes)|intros we deny;exact(he w we)]].
   + apply yes;intros[ze|ze];[exact(he z ze)|apply(proj2(power z));[|exact bad]].
     intros w wz;exact(proj1(RelativeHLogic.mem_congr B M hm w w z e (refl w)ze)wz).
 - intros x u y xa ua adj ih q power;apply finite_stable;intro deny.
   pose proof(RelativeCardCore.subset_core B M hm x a xa ca)as cx.
   pose proof(RelativeCardCore.member_core B M hm u a ua ca)as cu.
   apply(RelativeCardCore.powerset B M hm x cx);intros[p [cp px]].
   apply deny,(RelativeCardExpansion.finite_image B M hm p u cp cu (ih p px)).
   intro z;split;intros given bad.
   + apply(split_subset x u y z adj (proj1(power z)given)).
     intros[zx|[w [wx wz]]];apply bad;[left;apply px,zx|right;exists w;split;[apply px,wx|exact wz]].
   + apply given;intros[zp|[w [wp wz]]];apply(proj2(power z));try exact bad.
     * intros t tz. exact(RelativeCardFresh.join_old B M x u y adj t (proj1(px z)zp t tz)).
     * apply(RelativeCardAdjoin.join_included B M hm w u z y);[|exact(RelativeCardFresh.join_member B M hm x u y adj)|exact wz].
       intros t tw. exact(RelativeCardFresh.join_old B M x u y adj t (proj1(px w)wp t tw)).
Qed.
End Objects.
Print Assumptions finite_subset.
Print Assumptions finite_power.
