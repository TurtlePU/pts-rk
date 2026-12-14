(** Six original H sentences, closed over four slots. The exponent base
    uses the literal numeral-one formula. All slots are independent of
    the later source formula, its margin and its valuation. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Theories Syntax Hilbert HSetoidSemantics HInterpretation HOrdinalGraphs
 RelationalInterpretation HFullNatGraphLaws HFullNatGraphs HStandardNumerals HFiniteMarginSemantics.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardOrdinals
 RelativeCardPairs RelativeSumMargin RelativeSumRules.
Unset Implicit Arguments.
Inductive clause:=add0|addS|mul0|mulS|exp0|expS.
Definition law c:=match c with
 | add0=>hfg_add_zero_statement | addS=>hfg_add_successor_statement
 | mul0=>hfg_mul_zero_statement | mulS=>hfg_mul_successor_statement
 | exp0=>Imp(empty(Var 0))(Iff(h_full_nat_exp_formula(Var 0)(Var 1))
                  (instantiate1(hsn_numeral_template 1)(Var 1)))
 | expS=>hfg_exp_successor_statement end.
Definition sentence c:=hfm_prefix 4(law c).
Definition certificate:=forall c,Provable TH(sentence c).
Section Read.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation r:=(RelativeRecovery.interpret B M).
Local Abbreviation ext:=(hs_extend M).
Local Abbreviation tm:=(hs_term_denote M).
Local Abbreviation J:=(RelativeR.J B).
Local Abbreviation E:=(RelativeHLogic.eqv B M).
Local Abbreviation N:=(RelativeDomain.natural B M).
Local Abbreviation num:=(RelativeSumMargin.numeral B M).
Local Abbreviation next:=(RelativeCardOrdinals.successor B M).
Local Abbreviation A:=(RelativeSumMargin.addition B M).
Definition product x y z:=r(ext x(ext y(fun _=>z)))h_full_nat_mul_template.
Definition power x y:=r(ext x(fun _=>y))h_full_nat_exp_template.
Lemma mul_read v a b c:r v(h_full_nat_mul_formula a b c)<->product(tm v a)(tm v b)(tm v c).
Proof. unfold h_full_nat_mul_formula,h_instance,product;rewrite RelativeHLogic.substitution.
 apply(RelativeHLogic.ext B M _ 3 h_full_nat_mul_template_scoped);intros[|[|[|i]]]hi;try reflexivity;lia. Qed.
Lemma exp_read v a b:r v(h_full_nat_exp_formula a b)<->power(tm v a)(tm v b).
Proof. unfold h_full_nat_exp_formula,h_instance,power;rewrite RelativeHLogic.substitution.
 apply(RelativeHLogic.ext B M _ 2 h_full_nat_exp_template_scoped);intros[|[|i]]hi;try reflexivity;lia. Qed.
Lemma num_read v i a:r v(instantiate1(hsn_numeral_template i)a)<->num i(tm v a).
Proof. unfold instantiate1;rewrite RelativeHLogic.substitution;apply RelativeDomain.current,hsn_numeral_template_scoped. Qed.
Variable supplied:certificate.
Lemma open_at c v:r v(law c).
Proof.
 pose proof(RelativeHLogic.sound B M hm _ (supplied c) (fun i=>v(4+i)) (v 3)(v 2)(v 1)(v 0))as h.
 refine(proj1(RelativeRecovery.interpret_ext B M (law c) _ _ _) h).
 intros[|[|[|[|i]]]];reflexivity.
Qed.
Lemma natural_read a v:r v(hfg_nat_formula a)<->N(tm v a).
Proof. unfold hfg_nat_formula,instantiate1;rewrite RelativeHLogic.substitution;apply RelativeDomain.nat_read. Qed.
Ltac at_iff h := apply (proj1(RelativeCardPairs.iff_read _ _ _ _ _)) in h.
Lemma add_zero a b c (ha:N a)(hb:num 0 b):A a b c <-> E c a.
Proof.
 pose(v:=ext a(ext b(fun _=>c))). pose proof(open_at add0 v (proj2(natural_read (Var 0)v)ha) hb)as h.
 at_iff h;rewrite RelativeSumRules.add_read in h;exact h.
Qed.
Lemma add_succ a b s c (bs:next b s):A a s c <-> J(exists y,A a b y /\ next y c).
Proof.
 pose(v:=ext a(ext b(ext s(fun _=>c)))). pose proof(open_at addS v(proj2(RelativeCardOrdinals.succ_read B M (Var 1)(Var 2) v)bs))as h.
 at_iff h;rewrite RelativeSumRules.add_read,RelativeHLogic.existential in h.
 refine(iff_trans h (RelativeR.congr _ _ _ _));apply FirstOrderModel.ex_ext;intro y.
 rewrite RelativeHLogic.conjunction,RelativeSumRules.add_read,RelativeCardOrdinals.succ_read;reflexivity.
Qed.
Lemma mul_zero a b c (ha:N a)(hb:num 0 b):product a b c <-> num 0 c.
Proof.
 pose(v:=ext a(ext b(fun _=>c))). pose proof(open_at mul0 v (proj2(natural_read (Var 0)v)ha) hb)as h.
 at_iff h;rewrite mul_read in h;exact h.
Qed.
Lemma mul_succ a b s c (bs:next b s):product a s c <-> J(exists y,product a b y /\ A y a c).
Proof.
 pose(v:=ext a(ext b(ext s(fun _=>c)))). pose proof(open_at mulS v(proj2(RelativeCardOrdinals.succ_read B M (Var 1)(Var 2) v)bs))as h.
 at_iff h;rewrite mul_read,RelativeHLogic.existential in h.
 refine(iff_trans h (RelativeR.congr _ _ _ _));apply FirstOrderModel.ex_ext;intro y.
 rewrite RelativeHLogic.conjunction,mul_read,RelativeSumRules.add_read;reflexivity.
Qed.
Lemma exp_zero b c (hb:num 0 b):power b c <-> num 1 c.
Proof. pose(v:=ext b(fun _=>c));pose proof(open_at exp0 v hb)as h;at_iff h;rewrite exp_read,num_read in h;exact h. Qed.
Lemma exp_succ b s c (bs:next b s):power s c <-> J(exists y,power b y /\ A y y c).
Proof.
 pose(v:=ext b(ext s(fun _=>c))). pose proof(open_at expS v(proj2(RelativeCardOrdinals.succ_read B M (Var 0)(Var 1) v)bs))as h.
 at_iff h;rewrite exp_read,RelativeHLogic.existential in h.
 refine(iff_trans h (RelativeR.congr _ _ _ _));apply FirstOrderModel.ex_ext;intro y.
 rewrite RelativeHLogic.conjunction,exp_read,RelativeSumRules.add_read;reflexivity.
Qed.
End Read.
Print Assumptions add_succ.
Print Assumptions mul_succ.
Print Assumptions exp_succ.
