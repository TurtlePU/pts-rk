(** Recover the four tagged components of two independently chosen product
    endpoints. The physical rule-12 digit pays both grafts. *)
From Stdlib Require Import List Lia PeanoNat.
From ManuscriptProductInversion Require Family Views.
From ManuscriptProductShapes Require Shape.
From ManuscriptAnnotatedEquality Require Fold Query.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptBinderSources Require Intake.
From ManuscriptChangedBinders Require Window Funding.
From ManuscriptMeasuredBinder Require Bank Projection.
From ManuscriptFormationOperator Require Side.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptEqualityFamily Require Walk.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation op:=RuleGraph.product_eq.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation t:=Query.trace.

Theorem run : Shape.producer.
Proof.
 intros G e a p q lo X Y Z world guard parent low room actual left right use.
 set(cap:=Family.clock a p q).
 set(z:=Funding.middle lo).
 set(c:=RuleGraph.digit op a[p;q]).
 assert(key:le G c(e 0)).
 { rewrite(Fold.source_width _ _ world).
   pose(frame:=and_left _ _ _(Agreement.entry _ _ _(Fold.trace _ _ world))).
   exact(transitive _ _ _ _ parent(Payment.within _ _ _ _ _ 0(and_left _ _ _(and_left _ _ _(and_right _ _ _ frame))))). }
 assert(clock:le G(Succ cap)c).
 { exact(transitive _ _ _ _ (Walk.levels G 1 4 cap ltac:(lia))
    (Window.wrap G(RuleGraph.label op a)(RuleGraph.key op a)[p;q])). }
 assert(board:le G(Bank.width z)(t e 0)).
 { eapply transitive;[|exact room]. unfold z,Bank.width,Funding.middle.
   rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;apply Nat.leb_le;reflexivity. }
 pose(grow:=ArithmeticTermTowerBounds.increasing (512+2442+2442) G lo).
 pose(old:=transitive _ _ _ _ low grow).
 pose(pp:=Window.slot G(RuleGraph.key op a)[p;q]0 p eq_refl).
 pose(qq:=Window.slot G(RuleGraph.key op a)[p;q]1 q eq_refl).
 pose(dom:=Intake.domains _ _ _ _ _ _ _ _ _ actual).
 pose(fam:=Intake.bodies _ _ _ _ _ _ _ _ _ actual).
 pose(changed:=Family.changed G(e 0)(e 1)lo a p q(Fold.old _ _ world)guard low key actual).
 eapply(Views.both G e a z cap X Y Z world board old
   (transitive _ _ _ _ clock(transitive _ _ _ _ key old))(transitive _ _ _ _ clock parent)guard).
 - exact(and_intro _ _ _ (Side.grow _ _ _ _ _ _ grow pp(and_left _ _ _ dom))
      (Side.grow _ _ _ _ _ _ grow qq(and_left _ _ _ fam))).
 - exact(and_intro _ _ _ (Side.grow _ _ _ _ _ _ grow pp(and_right _ _ _ dom)) changed).
 - exact left.
 - exact right.
 - exact use.
Qed.
Print Assumptions run.
