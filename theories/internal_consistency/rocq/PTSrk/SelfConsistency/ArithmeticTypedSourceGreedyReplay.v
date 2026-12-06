(** The local deterministic greedy observation retains the observed endpoint
    of any other checker. Its triangle test uses at most 303 tower levels. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticNormalizedProgram ArithmeticFactTransport
 ArithmeticParallelPassData ArithmeticParallelPassBounds ArithmeticParallelPassInduction ArithmeticParallelPassShapes ArithmeticParallelPassObservation
 ArithmeticParallelPassFunctionality ArithmeticParallelPassViewSyntax ArithmeticTypedSourceParallelContractum ArithmeticTypedSourceSuperReplayHeight
 ArithmeticParallelPassExistence ArithmeticTermTowerBounds ArithmeticWorkerBodyParallelProgram ArithmeticDigitBounds ArithmeticAdditionCancellation.
Module ArithmeticTypedSourceGreedyReplay.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticParallelPassBounds.ArithmeticParallelPassBounds.
Local Abbreviation fs:=(nat->term).
Local Abbreviation share:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation obs:=ArithmeticParallelPassObservation.obs.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation act:=ArithmeticParallelPassObservation.ren.
Local Abbreviation scope:=ArithmeticParallelPassData.scope.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Theorem observe G w p q n t u (M:derives G (ready w p)) (N:derives G (frame q)) (O:derives G (obs q n t u))
 (B:derives G (Le (Add n t) w)) (S:derives G (scope w p n t)):derives G (ArithmeticParallelPassData.all_data w p n t u).
Proof.
 pose proof (ArithmeticParallelPassInduction.total G w p n t M B S) as A.
 apply (ArithmeticParallelPassData.open_result _ _ _ _ _ _ A);intros K f v m h;rewrite ArithmeticParallelPassData.all_data_rename.
 pose proof (m _ M) as mm;rewrite ready_rename in mm.
 pose proof (m _ N) as nn;rewrite ArithmeticParallelPassObservation.frame_rename in nn.
 pose proof (m _ O) as oo;rewrite ArithmeticParallelPassObservation.obs_rename in oo.
 eapply ArithmeticParallelPassShapes.equal_output;[eapply (ArithmeticParallelPassFunctionality.observed K (share (rename_term f w) (act f p)) (act f q));
 [apply ArithmeticTypedSourceParallelContractum.shared_model;exact mm|exact nn|apply or_right;eapply and_left;eapply and_right;exact h|exact oo]|exact h].
Qed.
Definition bound w:=Add (runs w) (Add (runs w) (forms w)).
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition forms_price G w:derives G (Le (forms w) (it 292 w)).
Proof.
 unfold forms;rewrite (ArithmeticTermTowerBounds.iterate_add 2 290);apply ArithmeticTermTowerBounds.sum_bound.
 all:rewrite (ArithmeticTermTowerBounds.iterate_add 54 236);eapply transitive;[|apply ArithmeticTermTowerBounds.monotone,ArithmeticTypedSourceSuperReplayHeight.body].
 all:match goal with |-derives _ (Le (ArithmeticNormalizedProgram.query ?op _) _)=>
 pose proof (ArithmeticTermTowerBounds.expression_bound (ArithmeticNormalizedProgram.query op [Var 0;Var 0]) G (fun _=>region w) (region w) (fun _=>reflexive _ _)) as H;
 unfold ArithmeticNormalizedProgram.query in H;rewrite ArithmeticCallSyntax.invoke_subst in H;exact H end.
Defined.
Definition radius G w p:derives G (Le (ArithmeticParallelPassViewSyntax.radius (share w p)) (it 301 w)).
Proof.
 change (derives G (Le (Add (runs w) (forms w)) (it 301 w)));rewrite (ArithmeticTermTowerBounds.iterate_add 2 299);apply ArithmeticTermTowerBounds.sum_bound;
 [apply ArithmeticTypedSourceSuperReplayHeight.graph|eapply transitive;[apply forms_price|apply (ArithmeticTermTowerBounds.height_monotone 292 299);lia]].
Defined.
Theorem data_price G w:derives G (Le (bound w) (it 303 w)).
Proof. unfold bound;rewrite (ArithmeticTermTowerBounds.iterate_add 2 301);apply ArithmeticTermTowerBounds.sum_bound;[eapply transitive;[apply ArithmeticTypedSourceSuperReplayHeight.graph|apply (ArithmeticTermTowerBounds.height_monotone 299 301);lia]|exact (radius G w (fun _=>Zero))]. Qed.
Theorem triangle_price G w:derives G (Le (it 80 (bound w)) (it 383 w)).
Proof. rewrite (ArithmeticTermTowerBounds.iterate_add 80 303);apply ArithmeticTermTowerBounds.monotone,data_price. Qed.
End ArithmeticTypedSourceGreedyReplay.
Print Assumptions ArithmeticTypedSourceGreedyReplay.observe.
Print Assumptions ArithmeticTypedSourceGreedyReplay.triangle_price.
