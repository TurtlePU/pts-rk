(** Numeric costs for original equality, including the numeral ceiling in
    the erasure-scope service. Keep its enormous literal value symbolic. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From ManuscriptArithmeticEquations Require AgreementBounds AgreementScope.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticTreeCodes ArithmeticNumeralExponent ArithmeticExponentLaws
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticEquality.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Lemma numeral_fits k G B:derives G(Le(numeral k)(it k B)).
Proof. induction k;[apply zero|]. eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact IHk|apply ArithmeticExponentLaws.lower]. Qed.
Theorem scope_digits G B:derives G(Le(AgreementScope.scope_width 5)(it 21 B)).
Proof.
 assert(E:8*4^(3+5)=2^19).
 { change (2^3*(2^2)^8=2^19)%nat;rewrite <-Nat.pow_mul_r,<-Nat.pow_add_r;reflexivity. }
 unfold AgreementScope.scope_width,AgreementBounds.tree_cap;rewrite E.
 eapply left_equality;[exact(ArithmeticNumeralExponent.power (2^19) G)|].
 eapply left_equality;[apply exponential,ArithmeticNumeralExponent.power|].
 do 2 apply ArithmeticExponentLaws.monotone;exact(numeral_fits 19 G B).
Qed.
Print Assumptions scope_digits.
