(** A finite-margin decomposition from two proofs in the original H
    Hilbert calculus. Soundness and witness elimination keep the answer B. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Theories Syntax Hilbert HSetoidSemantics HInterpretation HOrdinalGraphs
 RelationalInterpretation HFullNatGraphLaws HFullNatGraphs HMarginDecomposition HStandardNumerals.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardOrdinals
 RelativeCardPairs RelativeSumMargin.
Unset Implicit Arguments.

Section Rules.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation ext := (hs_extend M).
Local Abbreviation tm := (hs_term_denote M).
Local Abbreviation graph := (RelativeSumMargin.addition B M).
Local Abbreviation next := (RelativeCardOrdinals.successor B M).
Local Abbreviation N := (RelativeDomain.natural B M).
Local Abbreviation numeral := (RelativeSumMargin.numeral B M).
Lemma add_read v a b c:reads v (h_full_nat_add_formula a b c) <-> graph (tm v a)(tm v b)(tm v c).
Proof.
 unfold h_full_nat_add_formula,h_instance,RelativeSumMargin.addition. rewrite RelativeHLogic.substitution.
 apply(RelativeHLogic.ext B M h_full_nat_add_template 3 h_full_nat_add_template_scoped).
 intros [|[|[|i]]] hi;try reflexivity;lia.
Qed.
Variable base : Provable TH hfg_add_zero_statement.
Variable step : Provable TH hfg_add_successor_statement.

Lemma zero a z (na:N a)(empty:RelativeCardOrdinals.empty_set B M z):graph a z a.
Proof.
 pose(v:=ext a(ext z(fun _=>a))).
 pose proof(RelativeHLogic.sound B M hm _ base v)as h.
 assert(natural:reads v (hfg_nat_formula (Var 0))).
 { unfold hfg_nat_formula,instantiate1. rewrite RelativeHLogic.substitution,RelativeDomain.nat_read;exact na. }
 specialize(h natural empty).
 apply(proj1(add_read v (Var 0)(Var 1)(Var 2))),(proj2(proj1(RelativeCardPairs.iff_read B M v
   (h_full_nat_add_formula (Var 0)(Var 1)(Var 2)) (Eq(Var 2)(Var 0)))h)).
 apply RelativeHLogic.refl,hm.
Qed.
Lemma successor a b s y x (bs:next b s)(before:graph a b y)(yx:next y x):graph a s x.
Proof.
 pose(v:=ext a(ext b(ext s(fun _=>x)))).
 pose proof(RelativeHLogic.sound B M hm _ step v)as h.
 specialize(h(proj2(RelativeCardOrdinals.succ_read B M (Var 1)(Var 2)v)bs)).
 apply(proj1(add_read v (Var 0)(Var 2)(Var 3))),(proj2(proj1(RelativeCardPairs.iff_read B M v
    (h_full_nat_add_formula(Var 0)(Var 2)(Var 3))
    (Ex(And(h_full_nat_add_formula(Var 1)(Var 2)(Var 0))(Theories.successor(Var 0)(Var 4)))))h)).
 apply RelativeHLogic.existential,RelativeR.unit;exists y.
 rewrite RelativeHLogic.conjunction,add_read,RelativeCardOrdinals.succ_read;exact(conj before yx).
Qed.
Theorem decompose n t (nt:numeral(2*n)t) x (nx:N x):
 RelativeR.J B (exists a b,RelativeDomain.margin B M n a /\ RelativeDomain.margin B M n b /\ graph a b x).
Proof. exact(RelativeSumMargin.decompose B M hm zero successor n t nt x nx). Qed.

Theorem literal n v:reads v(hmd_decomposition_formula n).
Proof.
 intros has x natural. apply RelativeHLogic.stable;intro deny.
 apply RelativeHLogic.existential in has. apply has;intros[t num].
 apply RelativeDomain.nat_read in natural.
 apply(decompose n t (proj1(RelativeDomain.current B M (hsn_numeral_template(2*n))
   (hsn_numeral_template_scoped(2*n))(ext t v))num) x natural).
 intros[a [b [ma [mb sum]]]]. apply deny,RelativeHLogic.existential,RelativeR.unit;exists a.
 apply RelativeHLogic.existential,RelativeR.unit;exists b.
 rewrite !RelativeHLogic.conjunction,add_read.
 split;[|split;[|exact sum]];unfold instantiate1;rewrite RelativeHLogic.substitution;
   apply(proj2(RelativeDomain.current B M _ (h_nat_minus_template_scoped n) _));assumption.
Qed.
End Rules.
Print Assumptions decompose.
Print Assumptions literal.
