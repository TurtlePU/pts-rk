(** The remaining beta deduction has a binary body and an actual lambda
    operand. Its original typing supplies the product components, the two
    numerical grades and the declaration information at this occurrence. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticSourceLocations ArithmeticSourceBetaLeafCases ArithmeticSourceBetaCommonRoom
 ArithmeticSourceBetaHeadCases ArithmeticSourceBetaSelection ArithmeticSourceBinderOffsets ArithmeticSourceLambdaGrades ArithmeticTypedEnvironmentSyntax
 ArithmeticGuardedOperandCases ArithmeticGuardedArgumentWorker ArithmeticGuardedSourceArgument ArithmeticBinaryConstructors ArithmeticSourceTypedEndpoint.
Module ArithmeticGuardedBetaCases.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation endpt:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation tag:=ArithmeticBinaryConstructors.tag.
Definition remaining:=forall G e a b c r d i k w p wa wc wt wx v q j h u z shape left right A body,
 obs G e a b c r d i k w p wa wc wt wx v q j h u z->derives G (Eq (wt 7)(binary (tag shape) left right))->
 derives G (Eq (wx 7)(binary TLam A body))->
 ArithmeticSourceLambdaGrades.evidence G (at_model w)(p 2)(p 3)(wa 7)(p 11)(p 12) A body (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Theorem endpoints (solve:remaining):ArithmeticSourceBetaSelection.endpoints_with true.
Proof.
 apply ArithmeticSourceBetaHeadCases.endpoints.
 intros G e a b c r d i k w p wa wc wt wx v q j h u z shape left right O E.
 pose proof (ArithmeticSourceBinderOffsets.beta_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as I.
 pose proof (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as R.
 eapply ArithmeticGuardedOperandCases.choose;[exact (ArithmeticSourceBetaCommonRoom.source_model _ _ _ _ _ _ R)|exact (and_left _ _ _ (and_left _ _ _ I))| |].
 - intros J f m N;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
   pose proof (ArithmeticSourceBetaLeafCases.lift G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as obs0.
   exact (ArithmeticGuardedSourceArgument.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs0 (ArithmeticGuardedArgumentWorker.admissible _ _ _ N)).
 - intros J f A body m H;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
   pose proof (ArithmeticSourceBetaLeafCases.lift G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as obs0.
   pose proof (m _ E) as E0;cbn [rename_formula] in E0;rewrite ArithmeticBinaryConstructors.binary_rename in E0.
   exact (ArithmeticSourceLambdaGrades.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs0 H (solve _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ shape _ _ A body obs0 E0 H)).
Qed.
End ArithmeticGuardedBetaCases.
Print Assumptions ArithmeticGuardedBetaCases.endpoints.
