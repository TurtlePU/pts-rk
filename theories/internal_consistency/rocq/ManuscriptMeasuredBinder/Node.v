From Stdlib Require Import List Lia.
From ManuscriptMeasuredBinder Require Bank.
From ManuscriptFormationGraph Require RuleGraph GraftBudget MeasuredGraft MeasuredRow.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticCallEnvelope ArithmeticCallBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation px:=Workspace.price.
Definition field z:=px(px z).
Lemma low G z:le G z(Bank.width z).
Proof. apply ArithmeticTermTowerBounds.increasing. Qed.
Lemma high G z:le G z(px(Bank.width z)).
Proof. eapply transitive;[apply low|apply ArithmeticTermTowerBounds.increasing]. Qed.
Lemma fee G z : le G(px(field z))(Bank.width z).
Proof. unfold field,Workspace.price,Bank.width;rewrite <- !ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.height_monotone;lia. Qed.
Lemma room G z h (clock:le G(Succ h)z):derives G(GraftBudget.room(px(field z))(Bank.width z)h).
Proof.
 set(u:=fun i:nat=>match i with 0=>px(field z)|_=>Succ h end).
 change (GraftBudget.room _ _ _) with(Le(subst_term u(GraftBudget.limit(Var 0)(Var 1)))(Bank.width z)).
 eapply transitive;[apply ArithmeticTermTowerBounds.expression_bound with(B:=px(field z))|].
 - intros [|i];[apply reflexive|eapply transitive;[exact clock|]].
   unfold field,Workspace.price;rewrite <- !ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.increasing.
 - unfold field,Workspace.price,Bank.width;rewrite <- !ArithmeticTermTowerBounds.iterate_add.
   apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Theorem write G z R H k a ps h c (Q:=Bank.width z)(V:=px Q)
 (raw:derives G(model Q R(Succ Q)))(dim:derives G(Depth.model V H))
 (sc:Workspace.small G a(field z))(guard:derives G(RuleGraph.guard Q R k a))(tests:derives G(RuleGraph.tests k a))
 (length_ok:length ps=length(RuleGraph.kids k a))(fit:forall i p,nth_error ps i=Some p->le G p(field z))
 (children:MeasuredGraft.written G Q R ps(RuleGraph.kids k a))
 (heights:forall i p,nth_error ps i=Some p->derives G(DepthView.below V H p(Succ h)))
 (within:le G(Succ h)c)(bound:le G c z):
 derives G(MeasuredRow.pack Q R V H(RuleGraph.label k a)c).
Proof.
 pose(clock:=transitive _ _ _ _ within bound).
 assert(cost:ArithmeticCallEnvelope.field_envelopes G(GraftBudget.budget(px(field z))h)ps).
 { clear -fit. induction ps as [|p ps ih];[exact tt|split].
   - apply GraftBudget.raw;eapply transitive;[exact(fit 0 _ eq_refl)|apply ArithmeticTermTowerBounds.increasing].
   - apply ih;intros i x mem;exact(fit (S i)x mem). }
 pose(rows:=RuleGraph.construct G(field z)Q R V H k a h ps raw dim sc(fee G z)(room _ _ _ clock)
  (reflexive _ _)(transitive _ _ _ _ clock(low G z))guard tests length_ok cost children heights).
 exact(MeasuredRow.put _ _ _ _ _ _ _ _ _ (and_left _ _ _(and_right _ _ _ rows))(and_right _ _ _(and_right _ _ _ rows))within).
Qed.
Print Assumptions write.
