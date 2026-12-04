(** Pay the unchanged-family comparison and the literal reverse operand key. *)
From Stdlib Require Import Lia.
From ManuscriptPricedReturn Require Heights Payment.
From ManuscriptPricedJoin Require Family Common Join Key.
From ManuscriptPricedErasure Require Price.
From ManuscriptPassCertificateCost Require Double Physical.
From ManuscriptArithmeticDecoration Require Storage.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Lemma common G h:le G(Common.price h)(Family.price h).
Proof. apply Double.mono. eapply transitive;[apply Physical.steps_mono,Family.grow|].
 apply Renewal.step_count;lia. Qed.
Lemma reverse G pool e (pos:le G(Succ Zero)pool)(edge:le G e(Q pool)):
 le G(unary ESym e)(Q(Payment.erased pool)).
Proof. eapply transitive;[apply Join.sym_key,edge|apply Double.mono].
 eapply transitive;[apply(Payment.steps G 5 64 pool pool ltac:(lia) ltac:(lia) pos)|apply Heights.grow;lia].
 eapply transitive;[apply Heights.start|apply Heights.grow;lia].
Qed.
