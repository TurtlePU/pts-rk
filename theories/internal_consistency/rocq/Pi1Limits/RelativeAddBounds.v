(** The original successor equation also proves the two global subset bounds.
    Induction on the output set covers ordinal inputs at the top of a model. *)
From Hw Require Import Theories Syntax Hilbert HSetoidSemantics HInterpretation HOrdinalGraphs
 HFullNatGraphLaws HFullNatGraphs HNativeFullNatSyntax.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardOrdinals
 RelativeCardPoint RelativeCardSets RelativeCardCompare RelativeCardInduction RelativeCardPairs
 RelativeCardProof RelativeCardAddition RelativeSumMargin RelativeSumRules RelativeAddComparison.
Unset Implicit Arguments.
Definition body :=
 All(All(Imp(h_full_nat_add_formula(Var 1)(Var 0)(Var 2))
    (And(subset(Var 1)(Var 2))(subset(Var 0)(Var 2))))).
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation ext := (hs_extend M).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation natural := (RelativeDomain.natural B M).
Local Abbreviation succ := (RelativeCardOrdinals.successor B M).
Local Abbreviation empty_set := (RelativeCardOrdinals.empty_set B M).
Local Abbreviation graph := (RelativeSumMargin.addition B M).
Local Abbreviation sub := (RelativeCardSets.included B M).
Local Abbreviation refl := (RelativeHLogic.refl B M hm).
Local Abbreviation add_read := (RelativeSumRules.add_read B M).

Lemma naturals a b c (row:graph a b c):natural a /\ natural b /\ natural c.
Proof.
 pose(v:=ext a(ext b(fun _=>c))).
 change(reads v h_full_nat_add_template)in row. rewrite hns_add_exact_syntax in row.
 change(reads v(hns_add_lift_template(hns_add_stage_template 4)))in row.
 unfold hns_add_lift_template in row;rewrite !RelativeHLogic.conjunction,!RelativeCardAddition.nat_term in row.
 tauto.
Qed.
Lemma zero_output a e d (na:natural a)(zero:empty_set e)(row:graph a e d):E d a.
Proof.
 pose(v:=ext a(ext e(fun _=>d))).
 pose proof(RelativeCardAddition.zero_reads B M hm v
   (proj2(RelativeCardAddition.nat_term B M v (Var 0))na)zero)as both.
 apply RelativeCardPairs.iff_read in both. apply(proj1 both).
 exact(proj2(add_read v (Var 0)(Var 1)(Var 2))row).
Qed.
Lemma successors_included a b c d (oa:RelativeDomain.ordinal B M a)(ob:RelativeDomain.ordinal B M b)
 (ac:succ a c)(bd:succ b d)(ab:sub a b):sub c d.
Proof.
 assert(ad:R a d).
 { intro deny;apply(RelativeCardCompare.comparison B M hm a oa b ob).
   intros[member|[eq|reverse]].
   - apply(proj2(bd a));[apply RelativeR.unit;now right|exact deny].
   - apply(proj2(bd a));[apply RelativeR.unit;now left|exact deny].
   - exact(RelativeCardPoint.apart B M hm b (ab b reverse)). }
 intros x xc deny;apply(proj1(ac x)xc);intros[xa|xa].
 - exact(proj2(RelativeHLogic.mem_congr B M hm x a d d xa(refl d))ad deny).
 - apply(proj2(bd x));[apply RelativeR.unit;right;exact(ab x xa)|exact deny].
Qed.
Definition spec d := forall a b,graph a b d->sub a d /\ sub b d.
Lemma body_read v : reads v body <-> spec(v 0).
Proof.
 split;intros all a b row.
 - specialize(all a b (proj2(add_read (ext b(ext a v))(Var 1)(Var 0)(Var 2))row)).
   apply RelativeHLogic.conjunction in all;exact all.
 - apply RelativeHLogic.conjunction;exact(all a b (proj1(add_read (ext b(ext a v))(Var 1)(Var 0)(Var 2))row)).
Qed.
Variable word:Provable TH hfg_add_successor_statement.
Theorem subsets d : spec d.
Proof.
 pose(v:=fun _:nat=>d).
 apply(proj1(body_read(ext d v))).
 apply(RelativeCardInduction.formula_induction B M hm body v eq_refl).
 intros c ih;apply body_read;intros a b row.
 destruct(naturals a b c row)as[na [nb nc]].
 assert(result:RelativeR.J B (sub a c /\ sub b c)).
 { intro deny. pose proof(proj2 nb b (or_intror(refl b)))as view.
   apply RelativeHLogic.alternative in view;apply view;intros[pred|zero].
   - apply RelativeHLogic.existential in pred;apply pred;intros[n data].
     apply RelativeHLogic.conjunction in data as[_ step];apply RelativeCardOrdinals.succ_read in step.
     apply(proj1(RelativeAddComparison.graph_next B M hm word a n b c step)row).
     intros[q [before next]].
     destruct(proj1(body_read(ext q v))(ih q(RelativeCardOrdinals.self_in_successor B M hm q c next))
       a n before)as[aq nq].
     destruct(naturals a n q before)as[_ [nn n_q]].
     apply deny;split.
     + intros x xa;apply next,RelativeR.unit;right;apply aq,xa.
     + exact(successors_included n q b c (proj1 nn)(proj1 n_q)step next nq).
   - pose proof(zero_output a b c na zero row)as same;apply deny;split.
     + intros x xa;exact(proj2(RelativeHLogic.mem_congr B M hm x x c a (refl x)same)xa).
     + intros x xb no;exact(zero x xb). }
 split;intros x h no;apply result;intros[first second];[exact(first x h no)|exact(second x h no)].
Qed.
End Objects.
Theorem hilbert (word:Provable TH hfg_add_successor_statement):Provable TH hfg_add_bounds_statement.
Proof.
 apply(RelativeCardProof.complete_open 3);[reflexivity|reflexivity|].
 intros B M hm v row;apply RelativeHLogic.conjunction.
 exact(subsets B M hm word (v 2)(v 0)(v 1)
   (proj1(RelativeSumRules.add_read B M v (Var 0)(Var 1)(Var 2))row)).
Qed.
Print Assumptions subsets.
Print Assumptions hilbert.
