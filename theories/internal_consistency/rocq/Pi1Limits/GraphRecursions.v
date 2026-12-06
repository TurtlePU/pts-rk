(** Read the literal full-NAT multiplication and exponential equations
    at arbitrary valuations. Output bounds come from the addition graph. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Theories Syntax Hilbert HOrdinalGraphs HSetoidSemantics HInterpretation
 HNativeFullNatSyntax HFullNatGraphLaws HFullNatGraphs.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardCore
 RelativeCardOrdinals RelativeCardOrdinalTests RelativeCardPairs RelativeCardIdentity RelativeCardSets
 RelativeSumMargin RelativeSumRules RelativeCardAddition GraphIteration.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation reads:=(RelativeRecovery.interpret B M).
Local Abbreviation ext:=(hs_extend M).
Local Abbreviation tm:=(hs_term_denote M).
Local Abbreviation J:=(RelativeR.J B).
Local Abbreviation E:=(RelativeHLogic.eqv B M).
Local Abbreviation R:=(RelativeHLogic.member B M).
Local Abbreviation N:=(RelativeCardOrdinals.natural_core B M).
Local Abbreviation nat_obj:=(RelativeDomain.natural B M).
Local Abbreviation succ:=(RelativeCardOrdinals.successor B M).
Local Abbreviation empty_set:=(RelativeCardOrdinals.empty_set B M).
Local Abbreviation add:=(RelativeSumMargin.addition B M).
Definition graph (power:bool) a n c := if power then reads(ext n(fun _=>c))h_full_nat_exp_template
 else reads(ext a(ext n(fun _=>c)))h_full_nat_mul_template.
Definition base (power:bool) c := if power then J(exists z,empty_set z /\ succ z c) else empty_set c.
Lemma mul_read v a n c:reads v(h_full_nat_mul_formula a n c)<->graph false(tm v a)(tm v n)(tm v c).
Proof. unfold h_full_nat_mul_formula,h_instance,graph;rewrite RelativeHLogic.substitution.
 apply(RelativeHLogic.ext B M _ 3 h_full_nat_mul_template_scoped);intros[|[|[|i]]] hi;try reflexivity;lia. Qed.
Lemma exp_read v n c a:reads v(h_full_nat_exp_formula n c)<->graph true a(tm v n)(tm v c).
Proof. unfold h_full_nat_exp_formula,h_instance,graph;rewrite RelativeHLogic.substitution.
 apply(RelativeHLogic.ext B M _ 2 h_full_nat_exp_template_scoped);intros[|[|i]] hi;try reflexivity;lia. Qed.
Lemma one_read v c:reads v(h_full_nat_one_formula c)<->base true (tm v c).
Proof.
 unfold h_full_nat_one_formula,h_instance;rewrite RelativeHLogic.substitution.
 set(w:=fun i=>tm v(h_slots (cons c nil)i)).
 change (reads w(Ex(And(empty(Var 0))(Theories.successor(Var 0)(Var 1)))) <-> base true (tm v c)).
 rewrite RelativeHLogic.existential;apply RelativeR.congr;split;intros[z row];exists z;
 now rewrite RelativeHLogic.conjunction,RelativeCardOrdinals.succ_read in *.
Qed.
Lemma add_input a b c:add a b c->nat_obj a.
Proof.
 unfold RelativeSumMargin.addition;rewrite hns_add_exact_syntax.
 change (reads(ext a(ext b(fun _=>c)))(hns_add_lift_template(hns_add_stage_template 4))->nat_obj a).
 unfold hns_add_lift_template;rewrite RelativeHLogic.conjunction,RelativeCardAddition.nat_term;tauto.
Qed.
Lemma bounded_predecessor (bounds:Provable TH hfg_add_bounds_statement) a b d (nd:N d) (row:add a b d):
 N a /\ RelativeCardOrdinalTests.ordinal_le B M a d.
Proof.
 pose(v:=ext a(ext b(fun _=>d))).
 pose proof(RelativeHLogic.sound B M hm _ bounds v (proj2(RelativeSumRules.add_read B M v
   (Var 0)(Var 1)(Var 2))row))as h.
 apply RelativeHLogic.conjunction in h as[low _].
 change(RelativeCardSets.included B M a d)in low.
 assert(na:N a)by(split;[exact(add_input a b d row)|intro i;exact(RelativeCardOrdinals.rank_subset B M hm i a d low(proj2 nd i))]).
 split;[exact na|]. apply(proj1(RelativeCardOrdinalTests.order B M hm a d na nd)),RelativeR.unit.
 exists a;split;[exact low|apply RelativeCardIdentity.reflexive;[exact hm|apply RelativeCardCore.natural_in_core;assumption]].
Qed.
Definition zero_law (power:bool):=if power then hfg_exp_zero_statement else hfg_mul_zero_statement.
Definition step_law (power:bool):=if power then hfg_exp_successor_statement else hfg_mul_successor_statement.
Lemma zero_row power a e d (law:Provable TH(zero_law power))(na:N a)(zero:empty_set e):
 graph power a e d <-> base power d.
Proof.
 destruct power.
 - pose(v:=ext e(fun _=>d));pose proof(RelativeHLogic.sound B M hm _ law v zero)as h.
   apply RelativeCardPairs.iff_read in h. rewrite (exp_read v _ _ a),one_read in h;exact h.
 - pose(v:=ext a(ext e(fun _=>d)));pose proof(RelativeHLogic.sound B M hm _ law v)as h.
   assert(ok:reads v(hfg_nat_formula(Var 0)))by(apply(proj2(RelativeCardAddition.nat_term B M v(Var 0))),na).
   specialize(h ok zero);apply RelativeCardPairs.iff_read in h;rewrite mul_read in h;exact h.
Qed.
Lemma step_row power a n s d (law:Provable TH(step_law power))(ns:succ n s):
 graph power a s d <-> J(exists y,graph power a n y /\ add y (GraphIteration.other M power y a) d).
Proof.
 destruct power.
 - pose(v:=ext n(ext s(fun _=>d))). pose proof(RelativeHLogic.sound B M hm _ law v
   (proj2(RelativeCardOrdinals.succ_read B M (Var 0)(Var 1)v)ns))as h.
   apply RelativeCardPairs.iff_read in h;rewrite (exp_read v _ _ a),RelativeHLogic.existential in h.
   refine(iff_trans h (RelativeR.congr B _ _ _));split;intros[y row];exists y;
   now rewrite RelativeHLogic.conjunction,(exp_read _ _ _ a),RelativeSumRules.add_read in *.
 - pose(v:=ext a(ext n(ext s(fun _=>d)))). pose proof(RelativeHLogic.sound B M hm _ law v
   (proj2(RelativeCardOrdinals.succ_read B M (Var 1)(Var 2)v)ns))as h.
   apply RelativeCardPairs.iff_read in h;rewrite mul_read,RelativeHLogic.existential in h.
   refine(iff_trans h (RelativeR.congr B _ _ _));split;intros[y row];exists y;
   now rewrite RelativeHLogic.conjunction,mul_read,RelativeSumRules.add_read in *.
Qed.
End Objects.
Print Assumptions bounded_predecessor.
Print Assumptions zero_row.
Print Assumptions step_row.
