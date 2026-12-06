(** The three base clauses of the finite H calibration, with the exact
    four binders used by the verifier. *)
From Hw Require Import Theories Syntax Hilbert HSetoidSemantics RelationalInterpretation
 HFullNatGraphs HStandardNumerals.
From Pi1Limits Require RelativeCardAddition RelativeCardGraphBase RelativeRecovery ZeroMarginLaws.
Unset Implicit Arguments.

Lemma one_formula t :
 h_full_nat_one_formula t = instantiate1 (hsn_numeral_template 1) t.
Proof. reflexivity. Qed.

Lemma one_read B M (v:hs_valuation M) t :
 RelativeRecovery.interpret B M v (h_full_nat_one_formula t) <->
 RelativeRecovery.interpret B M v (instantiate1 (hsn_numeral_template 1) t).
Proof. rewrite one_formula;reflexivity. Qed.

Theorem addition : Provable TH (ZeroMarginLaws.sentence ZeroMarginLaws.add0).
Proof. exact(D_Gen(D_Gen(D_Gen(D_Gen RelativeCardAddition.hilbert_zero)))). Qed.

Theorem multiplication : Provable TH (ZeroMarginLaws.sentence ZeroMarginLaws.mul0).
Proof. exact(D_Gen(D_Gen(D_Gen(D_Gen RelativeCardGraphBase.hilbert_mul_zero)))). Qed.

Theorem power : Provable TH (ZeroMarginLaws.sentence ZeroMarginLaws.exp0).
Proof. exact(D_Gen(D_Gen(D_Gen(D_Gen RelativeCardGraphBase.hilbert_exp_zero)))). Qed.

Print Assumptions one_formula.
Print Assumptions addition.
Print Assumptions multiplication.
Print Assumptions power.
