(** Read the literal source application in the designated destination.
    The zero-length suffix also covers applications with a normal head. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticReadbackWitness ArithmeticClauseFormula ArithmeticParallelPassBounds ArithmeticParallelPassObservation
 ArithmeticWorkerBodyParallelProgram ArithmeticGreedyBoundedEndpoint ArithmeticLambdaWorkerProfile ArithmeticNormalHistoryConstructors ArithmeticCallBounds ArithmeticPairDeductions ArithmeticStructuralCallBounds
 ArithmeticTypedSourcePackets ArithmeticTypedSourceParallelContractum ArithmeticTypedSourceApplicationReadback ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses
 ArithmeticSourceLocations ArithmeticSourceStageConstruction ArithmeticTypedSourceReadbackWindow ArithmeticTypedSourceParallelFunding ArithmeticTypedSourceLocalSweeps ArithmeticBoundedDigits
 ArithmeticSourceApplicationRawReadback ArithmeticSourceApplicationReadbackPrice ArithmeticSourceSubstitutionDestination ArithmeticSourceSubstitutionReadbackPrice ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedModelSyntax.
Module ArithmeticSourceApplicationDestination.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticSourceLocations.ArithmeticSourceLocations ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation app:=(binary TApp).
Local Abbreviation prefix:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation shared:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation runs:=ArithmeticParallelPassBounds.runs.
Local Abbreviation region:=ArithmeticParallelPassBounds.region.
Local Abbreviation readable:=ArithmeticTypedSourceApplicationReadback.readable.
Local Abbreviation win:=ArithmeticTypedSourceParallelFunding.window.
Local Abbreviation digitF:=ArithmeticBoundedDigits.digitF.
Local Abbreviation final:=ArithmeticTypedSourceLocalSweeps.final.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in get z].
Definition accept G P Z N v p n f d F x g X u l (MP:derives G (conditions P)) (MZ:derives G (conditions Z)) (MN:derives G (conditions N))
 (M:derives G (ready v p)) (S0:derives G (Le (syntax_bound P) v)) (N0:derives G (Le (normal_bound P) v))
 (BS:derives G (Le (iterate 1100 v) (syntax_bound Z))) (BN:derives G (Le (iterate 1100 v) (normal_bound Z)))
 (df:derives G (read P n f d F)) (dx:derives G (read P n x g X)) (U:derives G (normal N n u)) (H:derives G (prefix (runs v)(p 4) n (app F X) u l)):
 derives G (readable Z n (app f x) u).
Proof.
 pose proof (ArithmeticGreedyBoundedEndpoint.from_prefix _ _ _ _ _ _ _ H) as E.
 pose proof (ArithmeticSourceApplicationReadbackPrice.total _ v p P _ _ _ _ _ _ _ _ _ S0 N0 df dx E) as c.
 eapply ArithmeticSourceSubstitutionDestination.transfer;[exact MZ|eapply transitive;[eapply and_left;exact c|exact BS]|eapply transitive;[eapply and_right;exact c|exact BN]|].
 exact (ArithmeticSourceApplicationRawReadback.original _ P (shared v p) N _ _ _ _ _ _ _ _ _ MP (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ M) MN df dx U H).
Defined.
Theorem staged G e mid stop v p N n f d F x g X u r l (SG:derives G (supplied e)) (F0:derives G (ArithmeticSourceStageConstruction.funded e mid))
 (O:derives G (ends e stop)) (W:derives G (win e mid stop 1178 (Succ r))) (V:derives G (digitF (e 6)(e 5)(final mid r) v)) (M:derives G (ready v p))
 (df:derives G (read (at_model mid) n f d F)) (dx:derives G (read (at_model mid) n x g X)) (MN:derives G (conditions N)) (U:derives G (normal N n u))
 (H:derives G (prefix (runs v)(p 4) n (app F X) u l)):derives G (readable (at_model stop) n (app f x) u).
Proof.
 pose proof (ArithmeticTypedSourceReadbackWindow.costs _ _ _ _ _ _ SG F0 O W V) as c.
 eapply (accept G (at_model mid)(at_model stop) N v p _ _ _ F _ _ X u l);[eapply and_left;do 2 eapply and_right;do 2 eapply and_left;exact F0|
 eapply and_left;do 2 eapply and_right;eapply and_left;exact O|exact MN|exact M|get c|get c| | |exact df|exact dx|exact U|exact H].
 - eapply transitive;[do 2 eapply and_right;exact c|apply ArithmeticTypedModelSyntax.syntax_cover].
 - eapply transitive;[do 2 eapply and_right;exact c|apply ArithmeticTypedModelSyntax.normal_cover].
Qed.
Definition still G v p n F X (BF:derives G (Le F v)) (BX:derives G (Le X v)):derives G (prefix (runs v)(p 4) n (app F X)(app F X) Zero).
Proof.
 apply (ArithmeticLambdaWorkerProfile.prefix_value _ _ _ _ _ _ _ (app F X)),ArithmeticNormalHistoryConstructors.singleton.
 pose proof (ArithmeticParallelPassBounds.source_region G v) as base.
 pose proof (ArithmeticParallelPassBounds.node_region G v ArithmeticBinaryConstructors.AppNode Zero Zero (zero _ _)(zero _ _)) as first.
 assert (tag:derives G (Le (atom TApp)(region v))) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|exact first]).
 unfold runs,ArithmeticWorkerBodyParallelProgram.query,invoke;eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact tag|apply ArithmeticStructuralCallBounds.pair_monotone;[exact (transitive _ _ _ _ BF base)|]].
 eapply transitive;[exact (transitive _ _ _ _ BX base)|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound].
Defined.
End ArithmeticSourceApplicationDestination.
Print Assumptions ArithmeticSourceApplicationDestination.staged.
Print Assumptions ArithmeticSourceApplicationDestination.still.
