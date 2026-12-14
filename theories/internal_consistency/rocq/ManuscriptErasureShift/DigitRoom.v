(** Pay for the fixed Church numerals without normalizing their unary cap. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From ManuscriptSignedShift Require Export ShiftFrame.
From ManuscriptArithmeticEquations Require AgreementScope AgreementBounds.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticNumeralExponent ArithmeticNumeralDeductions ArithmeticExponentLaws.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Lemma power_room G z n h (fit:derives G(Le(numeral n)(it h z))):
 derives G(Le(numeral(2^n))(it(S h)z)).
Proof. exact(left_equality _ _ _ _ (ArithmeticNumeralExponent.power n G)(ArithmeticExponentLaws.monotone _ _ _ fit)). Qed.
Lemma exponent_form:8*4^(3+5)=2^19.
Proof. change (2^3*(2^2)^(3+5)=2^19);rewrite <-Nat.pow_mul_r,<-Nat.pow_add_r;reflexivity. Qed.
Theorem room G z:derives G(Le(AgreementScope.scope_width 5)(it 7 z)).
Proof.
 pose(one:=power_room G z 0 0(zero G z)).
 pose(two:=power_room G z 1 1 one).
 pose(four:=power_room G z 2 2 two).
 pose(sixteen:=power_room G z 4 3 four).
 pose(five:=transitive _ _ _ _ (ArithmeticNumeralDeductions.order 16 5 ltac:(lia) G)sixteen).
 pose(thirty_two:=power_room G z 5 4 five).
 pose(nineteen:=transitive _ _ _ _ (ArithmeticNumeralDeductions.order 32 19 ltac:(lia) G)thirty_two).
 unfold AgreementScope.scope_width,AgreementBounds.tree_cap;rewrite exponent_form.
 exact(power_room G z (2^19) 6(power_room G z 19 5 nineteen)).
Qed.
Print Assumptions room.
