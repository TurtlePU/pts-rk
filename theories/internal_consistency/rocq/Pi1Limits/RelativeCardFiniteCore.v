(** Regularity on the successor of a natural rank index excludes a first
    nonfinite hierarchy level. This argument also applies to nonstandard
    indices in the answer-relative model. *)
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics HSetoidFiniteSets HSetoidCoreFinite HInterpretation.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets RelativeCardOrdinals
 RelativeCardCore RelativeCardTerms RelativeCardInduction RelativeCardAdjoin RelativeCardFinitePower.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation V := (hs_hierarchy M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation finite := (RelativeCardAdjoin.finite B M).
Local Abbreviation empty_set := (RelativeCardOrdinals.empty_set B M).
Local Abbreviation suc := (RelativeCardOrdinals.successor B M).
Local Abbreviation N := (RelativeCardOrdinals.natural_core B M).
Local Abbreviation hierarchy := (RelativeCardSets.hierarchy B M hm).
Local Abbreviation refl := (RelativeHLogic.refl B M hm).
Lemma level_empty e (he:empty_set e):empty_set(V e).
Proof. intros x xe;apply(proj1(hierarchy e x)xe);intros[z [ze _]];exact(he z ze). Qed.
Lemma level_successor x y (s:suc x y):RelativeCardCore.power B M (V x)(V y).
Proof.
 intro z;split.
 - intros zy w wz no. apply(proj1(hierarchy y z)zy);intros[t [ty bound]].
   apply(proj1(s t)ty);intros[tx|tx].
   + pose proof(RelativeDomain.term_congr B M hm (vh(Var 0))(fun _=>t)(fun _=>x)(fun _=>tx))as eq.
     exact(proj1(RelativeHLogic.mem_congr B M hm w w (V t)(V x)(refl w)eq)(bound w wz)no).
   + exact(RelativeCardOrdinals.level_trans B M hm x (V t)(RelativeCardSets.hierarchy_edge B M hm t x tx)w(bound w wz)no).
 - intro sub. apply hierarchy,RelativeR.unit;exists x;split;[exact(RelativeCardOrdinals.self_in_successor B M hm x y s)|exact sub].
Qed.
Lemma natural_member x y (nx:N x)(yx:R y x):N y.
Proof.
 destruct nx as[nx rx]. split;[exact(RelativeDomain.natural_child B M hm x y nx yx)|].
 intros[|n];[apply refl|apply RelativeR.unit;exists x;split;[exact yx|apply rx]].
Qed.
Lemma failure_def : RelativeCardSets.definable B M (fun x=>finite(V x)->B).
Proof.
 apply RelativeCardSets.definable_not. exists hcs_finite_level_property,(fun _=>hs_default M).
 split;[apply hcs_finite_level_property_language|intro x;apply RelativeCardAdjoin.finite_at].
Qed.
Theorem level_finite a (na:N a):finite(V a).
Proof.
 apply RelativeCardFinitePower.finite_stable;intro deny.
 apply(RelativeCardOrdinals.successor_core B M hm a na);intros[s [next ns]].
 apply(RelativeCardSets.separation B M hm s _ failure_def);intros[d cut].
 assert(ad:R a d)by(apply cut;split;[exact(RelativeCardOrdinals.self_in_successor B M hm a s next)|exact deny]).
 apply(RelativeCardInduction.regularity B M hm s d (fun x xd=>proj1(proj1(cut x)xd)) a ad).
 intros[r [rd minimal]];destruct(proj1(cut r)rd)as[rs bad].
 pose proof(proj2(proj1 ns) r (or_introl rs))as shape.
 apply RelativeHLogic.alternative in shape;apply shape;intros[pred|zero].
 - apply RelativeHLogic.existential in pred;apply pred;intros[x h].
   apply RelativeHLogic.conjunction in h as[_ succ];apply RelativeCardOrdinals.succ_read in succ.
   pose proof(RelativeCardOrdinals.self_in_successor B M hm x r succ)as xr.
   pose proof(proj1(proj1(proj1 ns)) r rs x xr)as xs.
   pose proof(natural_member s x ns xs)as nx.
   assert(fx:finite(V x)).
   { apply RelativeCardFinitePower.finite_stable;intro failure.
     apply(minimal x xr),cut;now split. }
   apply bad. exact(RelativeCardFinitePower.finite_power B M hm (V x)
     (RelativeCardCore.hierarchy_core B M hm x (RelativeCardCore.natural_in_core B M hm x nx)) fx (V r)
     (level_successor x r succ)).
 - apply bad,RelativeCardAdjoin.empty_finite,level_empty;exact zero.
Qed.
Theorem core_finite a (ca:core a):finite a.
Proof.
 apply RelativeCardFinitePower.finite_stable;intro no. apply ca;intros[n [nn an]].
 apply no. exact(RelativeCardFinitePower.finite_subset B M hm (V n)
  (RelativeCardCore.hierarchy_core B M hm n (RelativeCardCore.natural_in_core B M hm n nn))
  (level_finite n nn) a (RelativeCardOrdinals.level_trans B M hm n a an)).
Qed.
End Objects.
Print Assumptions level_finite.
Print Assumptions core_finite.
