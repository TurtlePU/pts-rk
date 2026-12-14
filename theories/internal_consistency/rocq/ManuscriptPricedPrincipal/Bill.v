(** Both deletion heights use the same charged application pool. The original
    cut itself bounds the old operand and the old family. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPositiveRouting Require HitTyping RoundBudget.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassCertificateCost Require Double Composition.
From ManuscriptPricedDeletion Require Ledger.
From ManuscriptPricedReturn Require AtApplication Heights Payment.
From ManuscriptPricedJoin Require Key.
From ManuscriptOperandWeakening Require Install Conversion.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Definition height:=Heights.scale 48.
Lemma cut_height G p:le G(Ledger.cut_height(height p)(height p))(Heights.scale 52 p).
Proof. apply Heights.add;[apply Heights.grow;lia|exact(Heights.times G 8 3 48 p _ ltac:(vm_compute;lia)(reflexive _ _))]. Qed.
Lemma output G p:le G(Ledger.height(height p)(height p))(Payment.written p).
Proof.
 eapply transitive with(t:=Heights.scale 53 p);[apply Heights.add|apply Heights.grow;lia].
 - apply cut_height.
 - eapply transitive;[exact(Heights.times G 8 3 48 p _ ltac:(vm_compute;lia)(reflexive _ _))|apply Heights.grow;lia].
Qed.
Lemma edges G p e r (pos:le G(Succ Zero)p)(eb:le G e(Q(height p)))(rev:le G r(Key.cap 5(height p))):
 Install.fit G(Q(Payment.erased p))[e;r].
Proof.
 apply Conversion.cons_fit;[eapply transitive;[exact eb|apply Double.mono,Heights.grow;lia]|].
 apply Conversion.cons_fit;[|apply Conversion.nil_fit]. eapply transitive;[exact rev|apply Double.mono].
 eapply transitive;[apply(Payment.steps G 5 48);[lia|lia|exact pos|apply reflexive]|apply Heights.grow;lia].
Qed.
Lemma fields G e a u B (fund:derives G(RoundBudget.funding e))
 (old:derives G(fact(e 11)(Succ(e 10))Substitute[Zero;a 8;a 6;a 14]))
 (operand:le G u(Q(height(AtApplication.pool e a))))(body:le G B(Q(height(AtApplication.pool e a)))):
 Install.fit G(Q(Payment.inputs(AtApplication.pool e a)))[u;B;a 8;a 6].
Proof.
 pose(p:=AtApplication.pool e a).
 assert(s:le G(Q(height p))(Q(Payment.inputs p)))by(apply Double.mono,Heights.grow;lia).
 pose(proj:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ fund)))).
 pose(low:=and_left _ _ _ proj).
 pose(raw:=Composition.raw G(e 20)(a 9)).
 assert(bound:le G(e 10)(Q(Payment.inputs p))).
 { eapply transitive;[exact low|eapply transitive;[exact raw|apply Double.mono]].
   eapply transitive;[apply Heights.operator|eapply transitive;[apply Heights.start|apply Heights.grow;lia]]. }
 repeat apply Conversion.cons_fit;first[exact(transitive _ _ _ _ operand s)|exact(transitive _ _ _ _ body s)|
  exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 old)bound)|exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2 old)bound)|apply Conversion.nil_fit].
Qed.
Print Assumptions output.
Print Assumptions fields.
