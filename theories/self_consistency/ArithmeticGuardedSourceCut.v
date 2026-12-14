(** In the remaining source cases the operand is a genuine abstraction and
    the substituted expression is binary. The original typing exposes the
    two concrete component grades on that same abstraction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticSourceLocations ArithmeticSourceApplicationObservations ArithmeticSourceApplicationSelection
 ArithmeticSourceApplicationHeadCases ArithmeticGuardedBetaCases ArithmeticSourceBinderOffsets ArithmeticSourceLambdaGrades
 ArithmeticGuardedOperandCases ArithmeticGuardedArgumentWorker ArithmeticGuardedSourceApplication ArithmeticTypedSourceParallelEntries
 ArithmeticSourceEndpointCut ArithmeticCutCheckerTrace ArithmeticBinaryConstructors.
Module ArithmeticGuardedSourceCut.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation obs:=ArithmeticSourceApplicationObservations.observations.
Local Abbreviation target:=ArithmeticSourceApplicationSelection.target.
Local Abbreviation sub:=ArithmeticTypedSourceParallelEntries.subject.
Local Abbreviation tag:=ArithmeticBinaryConstructors.tag.
Definition remaining:=forall G b e mid stop r d h C p w s mode v q j k u z shape left right A body,
 obs G b e mid stop r d h C p w s mode v q j k u z->derives G (Eq (sub mode w)(binary (tag shape) left right))->
 derives G (Eq (w 2)(binary TLam A body))->
 ArithmeticSourceLambdaGrades.evidence G (at_model mid)(p 0)(p 1)(w 10)(w 14)(w 15) A body (target mode (at_model stop) p w u z).
Theorem endpoints (solve:remaining):ArithmeticSourceApplicationSelection.endpoints.
Proof.
 apply ArithmeticSourceApplicationHeadCases.endpoints;intros G b e mid stop r d h C p w s mode v q j k u z shape left right O E.
 pose proof (ArithmeticSourceBinderOffsets.application_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as I.
 pose proof O as O0;destruct O0 as [[ce sg fund en rest code sb gr decls] D V F H Z].
 eapply ArithmeticGuardedOperandCases.choose;[exact (ArithmeticSourceApplicationSelection.input _ _ _ fund)|exact (and_left _ _ _ (and_left _ _ _ I))| |].
 - intros J f m N;rewrite ArithmeticSourceApplicationObservations.target_ren,at_model_rename.
   pose proof (ArithmeticSourceApplicationObservations.lift G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as obs0.
   exact (ArithmeticGuardedSourceApplication.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs0 (ArithmeticGuardedArgumentWorker.admissible _ _ _ N)).
 - intros J f A body m eq;rewrite ArithmeticSourceApplicationObservations.target_ren,at_model_rename.
   pose proof (ArithmeticSourceApplicationObservations.lift G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as obs0.
   pose proof (m _ E) as E0;cbn [rename_formula] in E0;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticSourceApplicationSelection.sub_ren in E0.
   exact (ArithmeticSourceLambdaGrades.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A body _ obs0 eq (solve _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ shape _ _ A body obs0 E0 eq)).
Qed.
Theorem derive (application:remaining)(beta:ArithmeticGuardedBetaCases.remaining):derives [] ArithmeticCutCheckerTrace.consistency.
Proof. exact (ArithmeticSourceEndpointCut.derive (endpoints application) (ArithmeticGuardedBetaCases.endpoints beta)). Qed.
End ArithmeticGuardedSourceCut.
Print Assumptions ArithmeticGuardedSourceCut.derive.
