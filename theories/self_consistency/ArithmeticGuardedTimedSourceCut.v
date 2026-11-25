(** Positive-length internal applications in the application and congruence
    source rules. Both child histories and the extra rows at an actual
    firing come from those rules' own reservation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticSourceLocations ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedSourceImages ArithmeticSourceApplicationSelection ArithmeticSourceApplicationObservations ArithmeticTypedSourceParallelEntries
 ArithmeticTypedSourceParallelFunding ArithmeticTypedSourceParallelResiduals ArithmeticTypedSourceParallelContractum ArithmeticTypedSourceLocalSweeps
 ArithmeticSourceBetaApplicationParts ArithmeticSelectedSourceHistories ArithmeticProjectedSweepWindow ArithmeticGuardedJointSourceRoom
 ArithmeticGuardedTimedApplication ArithmeticScopedApplicationCases ArithmeticTypedSourceTransfer ArithmeticParallelPassBounds ArithmeticTermTowerBounds.
Module ArithmeticGuardedTimedSourceCut.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation obs:=ArithmeticSourceApplicationObservations.observations. Local Abbreviation sel:=ArithmeticTypedSourceParallelEntries.selected.
Local Abbreviation ann:=ArithmeticTypedSourceParallelEntries.annotation. Local Abbreviation sub:=ArithmeticTypedSourceParallelEntries.subject.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation app:=(binary TApp).
Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation pair:=ArithmeticTypedSourceParallelResiduals.certificate. Local Abbreviation hit:=ArithmeticGuardedTimedApplication.exposed.
Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda. Local Opaque ArithmeticTermTowerBounds.iterate.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in get z].
Definition children G b e mid stop r d h C p w s mode v q j k u z f a
 (O:obs G b e mid stop r d h C p w s mode v q j k u z)(E:derives G (Eq (sub mode w)(app f a))):
 derives G (pair v (p 0)(ann mode w) f a (w 2)(w 15)).
Proof.
 destruct O as [base data digit0 fr ht hc];pose (win:=ArithmeticSourceApplicationSelection.window _ _ _ _ _ _ _ _ _ _ _ _ _ 384 ltac:(lia) base data).
 destruct base as [ce sg fund ends0 room rule raw grd origin];pose (M:=ArithmeticSourceApplicationSelection.input _ _ _ fund).
 pose (parts:=sel G (at_model mid) p w mode M data).
 pose (kt:=and_left _ _ _ (and_right _ _ _ parts)).
 pose (kids:=ArithmeticSourceBetaApplicationParts.children _ _ _ _ _ _ M kt E).
 eapply (ArithmeticTypedSourceLocalSweeps.at_row G e mid stop);[exact sg|exact fund|exact win|exact digit0|].
 repeat first [solve [get parts]|solve [get kids]|apply and_intro].
Qed.
Theorem literal G b e mid stop r d h C p w s mode v q j k u z f a q0 F V I K X
 (O:obs G b e mid stop r d h C p w s mode v q j k u z)(E:derives G (Eq (sub mode w)(app f a)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 0)(ann mode w) f (w 2)(w 15) F I))(HA:derives G (seen v q0 (p 0)(ann mode w) a (w 2)(w 15) V K))
 (pos:derives G (Le (Succ Zero)(w 15)))(plain:derives G (Imp (Not(lam F)) X))(fired:hit G e (shr v q)(shr v q0)(p 0)(w 15) u F V X):derives G X.
Proof.
 pose (resources:=ArithmeticSourceApplicationObservations.paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O).
 destruct O as [base data digit0 fr ht hc];pose (win:=ArithmeticSourceApplicationSelection.window _ _ _ _ _ _ _ _ _ _ _ _ _ 1178 ltac:(lia) base data).
 destruct base as [ce sg fund ends0 room rule raw grd origin];pose (mp:=ArithmeticSourceApplicationSelection.input _ _ _ fund).
 pose (mq:=conditions_at _ _ _ (and_left _ _ _ ends0)).
 pose (window:=ArithmeticProjectedSweepWindow.build G e mid stop (w 15) v sg fund ends0 win digit0).
 pose (charge:=ArithmeticGuardedJointSourceRoom.room G e mid stop (w 15) win ends0).
 pose (parts:=sel G (at_model mid) p w mode mp data).
 pose (kt:=and_left _ _ _ (and_right _ _ _ parts)).
 pose (kids:=ArithmeticSourceBetaApplicationParts.children _ _ _ _ _ _ mp kt E).
 pose (s0:=fun i=>nth i [p 0;w 2;sub mode w;f;a;w 15;u;F;V] Zero).
 eapply (ArithmeticGuardedTimedApplication.analyze G e mid v (syntax_bound(at_model stop))(syntax_table(at_model stop))(shr v q)(shr v q0) s0 j I K);
 [exact window| |exact charge|exact pos|get ht|get HF|get HA|exact plain|exact fired].
 unfold ArithmeticScopedApplicationCases.inputs,s0;cbn [nth];repeat first [exact (ArithmeticTypedSourceTransfer.joint _ _ mp)|
 exact (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ fr)|exact (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ P0)|
 exact (original_model _ _ mq)|solve [eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone 201 384);lia|get resources]]|
 solve [get parts]|solve [get kids]|exact E|apply and_intro].
Qed.
End ArithmeticGuardedTimedSourceCut.
Print Assumptions ArithmeticGuardedTimedSourceCut.children.
Print Assumptions ArithmeticGuardedTimedSourceCut.literal.
