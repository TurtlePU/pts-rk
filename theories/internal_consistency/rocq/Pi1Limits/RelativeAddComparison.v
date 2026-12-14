(** Compare the published full-NAT addition graph and cardinal addition on
    arbitrary natural-core ordinals. The induction formula is Hw's own
    comparison template with the output bounded by a fixed ordinal. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Theories Syntax Hilbert HSetoidSemantics HInterpretation HOrdinalGraphs
 HFullNatGraphLaws HFullNatGraphs HFullNatCardinalComparison HSetoidCardinalOperations.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardCore
 RelativeCardOrdinals RelativeCardOrdinalTests RelativeCardOrdinalWitness RelativeCardSchemeCut
 RelativeCardReadAtoms RelativeCardPairs RelativeCardTables RelativeCardZero RelativeCardAddition
 RelativeSumMargin RelativeSumRules RelativeAddRows.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation tm := (hs_term_denote M).
Local Abbreviation ext := (hs_extend M).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation N := (RelativeCardOrdinals.natural_core B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation succ := (RelativeCardOrdinals.successor B M).
Local Abbreviation ord := (RelativeCardOrdinalTests.ordinal_le B M).
Local Abbreviation empty_set := (RelativeCardOrdinals.empty_set B M).
Local Abbreviation graph := (RelativeSumMargin.addition B M).
Local Abbreviation plus := (fun l r=>RelativeCardReadAtoms.binary_result B M l r 0).
Local Abbreviation add_read := (RelativeSumRules.add_read B M).

Lemma card_read v a b c l r :
 reads v(hcf_add_formula a b c l r) <-> plus(tm v l)(tm v r)(tm v a)(tm v b)(tm v c).
Proof.
 unfold hcf_add_formula,h_instance;rewrite RelativeHLogic.substitution.
 unfold hcs_addition_template,RelativeCardReadAtoms.binary_result.
 rewrite RelativeHLogic.existential;apply RelativeR.congr;split;intros[z row];exists z;
 now rewrite RelativeHLogic.conjunction,RelativeCardTables.coproduct_read,RelativeCardZero.equiv_read in *.
Qed.
Lemma motive v : reads v hfg_add_comparison_template <->
 forall d,ord d (v 2) -> (graph(v 1)(v 0)d <-> plus(v 3)(v 4)(v 1)(v 0)d).
Proof.
 unfold hfg_add_comparison_template. split;intros h d.
 - intro bound;specialize(h d (proj2(RelativeHLogic.alternative B M (ext d v) (mem (Var 0)(Var 3))(Eq (Var 0)(Var 3)))bound)).
   change(reads(ext d v)(Iff (h_full_nat_add_formula(Var 2)(Var 1)(Var 0))
     (hcf_add_formula(Var 2)(Var 1)(Var 0)(Var 4)(Var 5))))in h.
   now rewrite RelativeCardPairs.iff_read,add_read,card_read in h.
 - intro bound;apply RelativeCardPairs.iff_read;rewrite add_read,card_read.
   apply h,(proj1(RelativeHLogic.alternative B M (ext d v) (mem (Var 0)(Var 3))(Eq (Var 0)(Var 3)))),bound.
Qed.

Lemma graph_zero a e d (na:N a)(empty:empty_set e): graph a e d <-> E d a.
Proof.
 pose(v:=ext a(ext e(fun _=>d))).
 pose proof(RelativeCardAddition.zero_reads B M hm v)as h.
 assert(nat_a:reads v(hfg_nat_formula(Var 0))).
 { apply(proj2(RelativeCardAddition.nat_term B M v (Var 0)));exact(proj1 na). }
 specialize(h nat_a empty).
 change(reads v(Iff(h_full_nat_add_formula(Var 0)(Var 1)(Var 2))(Eq(Var 2)(Var 0))))in h.
 apply RelativeCardPairs.iff_read in h;rewrite add_read in h;exact h.
Qed.
Variable word:Provable TH hfg_add_successor_statement.
Lemma graph_next a n s d (step:succ n s):
 graph a s d <-> J(exists q, graph a n q /\ succ q d).
Proof.
 pose(v:=ext a(ext n(ext s(fun _=>d)))).
 pose proof(RelativeHLogic.sound B M hm _ word v
   (proj2(RelativeCardOrdinals.succ_read B M (Var 1)(Var 2)v)step))as h.
 change(reads v(Iff(h_full_nat_add_formula(Var 0)(Var 2)(Var 3))
    (Ex(And(h_full_nat_add_formula(Var 1)(Var 2)(Var 0))(Theories.successor(Var 0)(Var 4))))))in h.
 rewrite RelativeCardPairs.iff_read,add_read,RelativeHLogic.existential in h.
 refine(iff_trans h _);apply RelativeR.congr;split;intros[q rest];exists q;
 now rewrite RelativeHLogic.conjunction,add_read,RelativeCardOrdinals.succ_read in *.
Qed.

Theorem addition l r a b c (cl:core l)(cr:core r)(apart:E l r->B)(na:N a)(nb:N b)(nc:N c):
 graph a b c <-> plus l r a b c.
Proof.
 pose(env:=ext a(ext c(ext l(fun _=>r)))).
 assert(all:forall n,N n->reads(ext n env)hfg_add_comparison_template).
 { apply(RelativeCardSchemeCut.nat_induction B M hm _ env hfg_add_comparison_language).
   - intros e ne empty;apply motive;intros d bound.
     pose proof(RelativeCardOrdinalWitness.segment_natural B M hm d c nc bound)as nd.
     change(graph a e d <-> plus l r a e d).
     rewrite(graph_zero a e d na empty).
     symmetry;exact(RelativeAddRows.zero B M hm l r cl cr a e d na ne nd empty).
   - intros n s nn ns next known.
     pose proof(proj1(motive(ext n env))known)as ih.
     apply motive;intros d bound.
     pose proof(RelativeCardOrdinalWitness.segment_natural B M hm d c nc bound)as nd.
     change(graph a s d <-> plus l r a s d).
     rewrite(graph_next a n s d next);split;intros old deny.
     + apply old;intros[q [addition_q qd]].
       pose proof(RelativeCardOrdinals.self_in_successor B M hm q d qd)as member.
       assert(q_below:ord q d)by(apply RelativeR.unit;now left).
       pose proof(RelativeCardOrdinalWitness.segment_natural B M hm q d nd q_below)as nq.
       pose proof(RelativeAddRows.transitive B M hm q d c nc q_below bound)as qc.
       exact(proj2(RelativeAddRows.next_equation B M hm l r cl cr apart a n s q d na nn ns nq nd
         next (proj1(ih q qc)addition_q))qd deny).
     + apply(RelativeAddRows.predecessor B M hm l r cl cr apart a n s d na nn ns nd next old).
       intros[q [nq [q_below [card_q qd]]]]. apply deny;exists q;split;[|exact qd].
       exact(proj2(ih q(RelativeAddRows.transitive B M hm q d c nc q_below bound))card_q). }
 apply(proj1(motive(ext b env))(all b nb) c).
 apply RelativeR.unit;right;apply RelativeHLogic.refl,hm.
Qed.

Theorem at_valuation l r (cl:core l)(cr:core r)(apart:E l r->B) v (na:N(v 0))(nb:N(v 1))(nc:N(v 2)):
 reads v h_full_nat_add_template <-> plus l r (v 0)(v 1)(v 2).
Proof.
 refine(iff_trans _ (addition l r _ _ _ cl cr apart na nb nc)).
 unfold RelativeSumMargin.addition. apply(RelativeHLogic.ext B M _ 3 h_full_nat_add_template_scoped).
 intros[|[|[|i]]] small;try reflexivity;lia.
Qed.
End Objects.
Print Assumptions graph_next.
Print Assumptions addition.
Print Assumptions at_valuation.
