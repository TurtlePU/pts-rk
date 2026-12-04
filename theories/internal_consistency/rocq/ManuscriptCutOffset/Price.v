(** Price each fixed raw service at its input width.  Sharing the
    intermediate width avoids expanding the final expression as a tree. *)
From Stdlib Require Import Lia.
From ManuscriptCutOffset Require Bank.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticScopeCarrier
 ArithmeticOffsetShiftEnvelopes ArithmeticInterchangeCarrier ArithmeticOffsetScopeOperations ArithmeticRawSubstitutionModelSyntax
 ArithmeticSubstitutionTransportCarrier ArithmeticShiftEnvelopes ArithmeticOrderDeductions.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Definition completion B:=Add(ArithmeticInterchangeCarrier.limit B)(ArithmeticOffsetScopeOperations.limit B).
Definition compact:=ArithmeticRawSubstitutionModelSyntax.target.
Definition after_compact:=ArithmeticScopeCarrier.scope_limit.
Definition after_scope:=ArithmeticShiftEnvelopes.limit.
Definition after_shift:=ArithmeticSubstitutionTransportCarrier.limit.
Definition levels (f:term->term):=height(f(Var 0)).
Definition fee:=levels after_shift+(levels after_scope+(levels after_compact+
 (levels compact+(levels completion+levels Bank.images)))).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Ltac pay op input G:=
 exact(expression_bound (op(Var 0)) G (fun _=>input) input (fun _=>reflexive _ _)).
Lemma images G W:le G(Bank.images W)(iterate(levels Bank.images)W).
Proof. pay Bank.images W G. Qed.
Lemma complete G W:le G(completion W)(iterate(levels completion)W).
Proof. pay completion W G. Qed.
Lemma compacted G W:le G(compact W)(iterate(levels compact)W).
Proof. pay compact W G. Qed.
Lemma scoped G W:le G(after_compact W)(iterate(levels after_compact)W).
Proof. pay after_compact W G. Qed.
Lemma shifted G W:le G(after_scope W)(iterate(levels after_scope)W).
Proof. pay after_scope W G. Qed.
Lemma transported G W:le G(after_shift W)(iterate(levels after_shift)W).
Proof. pay after_shift W G. Qed.
Theorem receiver G W:le G(Bank.receiver W)(iterate fee W).
Proof.
 unfold fee;rewrite !iterate_add.
 eapply transitive;[apply transported|apply monotone];eapply transitive;[apply shifted|apply monotone].
 eapply transitive;[apply scoped|apply monotone];eapply transitive;[apply compacted|apply monotone].
 eapply transitive;[apply complete|apply monotone];apply images.
Qed.
Eval vm_compute in fee.
Lemma scheduled G W:le G(Bank.receiver W)(iterate 1024 W).
Proof. eapply transitive;[apply receiver|apply height_monotone;vm_compute;lia]. Qed.
Print Assumptions scheduled.
