(** Recover all deletion input heights from the two certificate keys and
    the one principal body classifier visible to generation. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticAdditionOrder ArithmeticMultiplicationOrder.
From ManuscriptPricedReturn Require Heights Payment.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptPricedDeletion Require Ledger.
From ManuscriptPricedLabels Require Budget.
From ManuscriptPricedPrincipal Require Bill.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition input:=Heights.scale 40.
Definition expanded p:=Budget.height(input p).
Lemma room G p(pos:le G(Succ Zero)p):le G(expanded p)(Bill.height p).
Proof.
 eapply transitive with(t:=Heights.scale 47 p);[|apply Heights.grow;lia].
 apply(Heights.times G 64 6 41);[vm_compute;lia|].
 exact(Payment.steps G 1 40 p (input p) ltac:(lia) ltac:(lia) pos(reflexive _ _)).
Qed.
Lemma score G x y (xy:le G x y):le G(Double.score x x)(Double.score y y).
Proof. apply ArithmeticAdditionOrder.monotone;[exact xy|apply ArithmeticMultiplicationOrder.right_monotone,xy]. Qed.
Lemma key G p c(pos:le G(Succ Zero)p)(old:le G c(Double.ceiling(Ledger.height(expanded p)(expanded p)))):
 le G c(Double.ceiling(Ledger.height(Bill.height p)(Bill.height p))).
Proof.
 pose(h:=room G p pos);eapply transitive;[exact old|apply Double.mono].
 apply ArithmeticAdditionOrder.monotone;[apply score,h|apply ArithmeticMultiplicationOrder.right_monotone,h].
Qed.
Print Assumptions key.
