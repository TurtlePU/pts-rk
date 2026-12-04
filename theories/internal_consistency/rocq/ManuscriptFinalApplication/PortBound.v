(** The local writer can be queried with a zero induction ceiling.
    The trace, original site and request are independent of this register.
    In this instance every legal recursive call has contradictory fees. *)
From Stdlib Require Import Lia.
From ManuscriptWholePair Require Walk Schema Request.
From ManuscriptSourceTyping Require PhysicalWrites.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticExponentLaws ArithmeticTermTowerBounds.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition with_bound (e:env) z (i:nat) := match i with O=>z|S j=>e(S j) end.
Lemma ceiling_needed G e c u (fit:Schema.fit G e u)(asked:derives G(Walk.rest e c u)):
 derives G(Le(Succ Zero)(e 0)).
Proof.
 pose(fees:=and_right _ _ _(and_right _ _ _(and_right _ _ _ asked))).
 assert(write_room:derives G(Le(PhysicalWrites.width(u 21))(u 22))).
 { do 5 apply and_right in fees;exact(and_left _ _ _ fees). }
 eapply transitive;[|exact(fit 22 ltac:(lia))].
 eapply transitive;[|exact write_room].
 eapply transitive;[|apply ArithmeticTermTowerBounds.height_monotone with(k:=1);lia].
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|apply ArithmeticExponentLaws.lower].
Qed.
Theorem empty_ports G e k a b : Walk.children G(with_bound e Zero)k a b.
Proof.
 intros J f m i inside u p fit judgment tag asked.
 pose(impossible:=ceiling_needed J(act f(with_bound e Zero))p u fit asked).
 apply false_elim. exact(imp_elim _ _ _ (arithmetic J _ (successor_nonzero Zero))
  (forward _ _ _ (arithmetic J _ (order_zero(Succ Zero)))impossible)).
Qed.
Theorem erase_calls k (write:Walk.writer k) G e c v a b (world:Schema.world G e)
 (req:derives G(Request.inputs(Schema.trace e)(e 1)c v))(node:Walk.site G e c v k a b):
 derives G(Request.result v).
Proof. exact(write G(with_bound e Zero)c v a b world req node(empty_ports G e k a b)). Qed.
Print Assumptions erase_calls.
