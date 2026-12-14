(** Closed constant choices and direct double-exponential allowances for
    either physical child. Large constants use the object exponent. *)
From Stdlib Require Import List Lia.
Import ListNotations.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticExponentLaws ArithmeticNumeralDeductions
 ArithmeticNumeralExponent ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticQuantifierBlocks.
From ManuscriptPassCertificateCost Require Hit Composition Double.
From ManuscriptApplicationMargin Require Margin.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Import ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation weight := Composition.weight.
Local Abbreviation Q := Double.ceiling.
Definition generous:=Exp(numeral 16).
Lemma power_fits G k (small:k<=512):le G(Exp(numeral k))Margin.limit.
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticNumeralDeductions.order,small. Qed.
Theorem full G B a g A T f u p q:
 le G(Margin.charge generous generous(weight B p)(weight B q))(weight B(Hit.whole a g A T f u p q)).
Proof. apply Margin.uniform;apply power_fits;lia. Qed.
Theorem conversion G B a g A T f u p q:
 le G(Margin.charge(numeral 256)(numeral 1024)(weight B p)(weight B q))(weight B(Hit.whole a g A T f u p q)).
Proof.
 apply Margin.uniform.
 - eapply left_equality;[exact(ArithmeticNumeralExponent.power 8 G)|apply power_fits;lia].
 - eapply left_equality;[exact(ArithmeticNumeralExponent.power 10 G)|apply power_fits;lia].
Qed.
Lemma input G B key:derives G(Composition.ticket B key key).
Proof. eapply transitive;[|apply(ArithmeticTermTowerBounds.increasing 2)].
 eapply transitive;[apply successor_right,reflexive|apply Margin.plain].
Qed.
Theorem ceiling G B a g A T f u p q C O h (coef:le G C Margin.limit)(offset:le G O Margin.limit)
 (cost:le G h(Margin.charge C O(weight B p)(weight B q))):
 le G(Q h)(Q(weight B(Hit.whole a g A T f u p q))).
Proof. apply Double.mono;eapply transitive;[exact cost|apply Margin.uniform;assumption]. Qed.
Definition statement :=
 let v:=Var in ArithmeticQuantifierBlocks.alls 11
 (Imp(Le(v 9)Margin.limit)(Imp(Le(v 10)Margin.limit)
 (Le(Margin.charge(v 9)(v 10)(weight(v 0)(v 7))(weight(v 0)(v 8)))
    (weight(v 0)(Hit.whole(v 1)(v 2)(v 3)(v 4)(v 5)(v 6)(v 7)(v 8)))))).
Theorem universal:derives [] statement.
Proof. do 11 apply all_intro;do 2 apply imp_intro;apply Margin.uniform;[apply under,here|apply here]. Qed.
Print Assumptions universal.
Print Assumptions full.
Print Assumptions conversion.
Print Assumptions input.
Print Assumptions ceiling.
