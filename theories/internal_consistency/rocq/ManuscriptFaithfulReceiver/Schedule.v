(** One fixed window for the prefix Code, entering Code and both lookup writes. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedContextRecovery ArithmeticCallSyntax ArithmeticContextInsertionSyntax
 ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticAdditionCancellation.
From ManuscriptArithmeticDecoration Require TagPackets Storage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFaithfulWrites Require Payment Compact Declaration.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ext:=(binary GExtend).
Definition board z:=it 128 z.
Definition fee z:=Workspace.price(board z).
Lemma levels z:fee z=it 384 z. Proof. exact (eq_sym (ArithmeticTermTowerBounds.iterate_add 256 128 z)). Qed.
Lemma below G z X k (room:le G(fee z)X)(ok:k<=384):le G(it k z)X.
Proof. rewrite levels in room;eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone;exact ok|exact room]. Qed.
Lemma raw G z q (inc:le G q z):le G q(board z).
Proof. exact(transitive _ _ _ _ inc(ArithmeticTermTowerBounds.increasing 128 G z)). Qed.
Lemma tag G z q (inc:le G q z):le G(Storage.ceiling q)(it 64 z).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound (Storage.ceiling(Var 0))G(fun _=>q)z(fun _=>inc))as h.
 rewrite TagPackets.ceiling_sub in h;eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Lemma widen G z:le G(it 64 z)(board z).
Proof. apply ArithmeticTermTowerBounds.height_monotone;lia. Qed.
Lemma addresses G z W V q D E A g (qr:le G q z)(d:le G D z)(e:le G E z)
 (a:le G A(Storage.ceiling q))(grade:le G g q)(raw_fee:le G(fee z)W)(six_fee:le G(fee z)V):
 derives G(ManuscriptFaithfulWrites.Payment.room(board z) W V D E A g).
Proof.
 pose(seed:=ArithmeticTermTowerBounds.increasing 64 G z).
 pose(raise:=fun x (h:le G x z)=>transitive _ _ _ _ h seed).
 assert(join:forall x y,le G x(it 64 z)->le G y(it 64 z)->le G(ext x y)(board z)).
 { intros x y l r;change(le G(ext x y)(it(64+64)z));rewrite ArithmeticTermTowerBounds.iterate_add.
   pose proof(ArithmeticTermTowerBounds.expression_bound(ext(Var 0)(Var 1))G(fun i=>match i with 0=>x|_=>y end)(it 64 z)ltac:(intros [];assumption))as h.
   rewrite ArithmeticContextInsertionSyntax.binary_subst in h. eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia]. }
 exact(and_intro _ _ _ (join D A(raise _ d)(transitive _ _ _ _ a(tag G z q qr)))
   (and_intro _ _ _(join E g(raise _ e)(raise _ (transitive _ _ _ _ grade qr)))(and_intro _ _ _ raw_fee six_fee))).
Qed.
Lemma context_budget G z n D (dn:le G n z)(d:le G D z):
 le G(ArithmeticFusedContextRecovery.capacity(invoke Context[n;D]))(board z).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound
  (ArithmeticFusedContextRecovery.capacity(invoke Context[Var 0;Var 1]))G(fun j=>match j with 0=>n|_=>D end)z
  ltac:(intros [];assumption))as h.
 rewrite ArithmeticFusedContextRecovery.capacity_subst,ArithmeticCallSyntax.invoke_subst in h.
 eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Print Assumptions addresses.
Print Assumptions context_budget.
