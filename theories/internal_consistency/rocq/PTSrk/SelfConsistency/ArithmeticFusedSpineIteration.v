(** The common numerical spine bound and the computed judgments share
    the very same bounded original body and codomain witnesses. A single
    spare entry pays for the next app before those witnesses are opened. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping
 ArithmeticNumericEnvelopes ArithmeticRawExponentBudget ArithmeticEnvironmentCodeBudget ArithmeticCallEnvelope ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup ArithmeticWorkerConstructionSetup ArithmeticWorkerBodyRankOneResult ArithmeticFusedRankOneReplaceBound
 ArithmeticFusedSpineLength ArithmeticFusedSpineOrigin ArithmeticFusedSpineAdvance ArithmeticFusedSpineStep ArithmeticFusedSpineContinue ArithmeticFusedSpineAllowance.
Module ArithmeticFusedSpineIteration.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedSpineLength.ArithmeticFusedSpineLength.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation scope:=ArithmeticFusedSpineContinue.scope.
Local Abbreviation move:=ArithmeticFusedSpineStep.move.
Definition spare w root:=Exp (ArithmeticRawExponentBudget.exponent Zero (seed w root) (Add Zero (Succ root))).
Definition reserve G w root j t C E u (ST:derives G (state w root j t C E)) (U:derives G (Le u (ArithmeticWorkerBodyRankOneResult.code w))):
 derives G (Le (ext E u) (spare w root)).
Proof.
 pose proof (and_left _ _ _ (values _ _ _ _ _ _ _ ST)) as J.
 assert (Y:derives G (ArithmeticEnvironmentCodeBudget.result Zero Zero (seed w root) (Succ j) (ext E u))).
 { apply ArithmeticEnvironmentCodeBudget.extension;[do 2 eapply and_right;exact ST|].
   apply ArithmeticRawExponentBudget.input,below;eapply transitive;[exact U|].
   eapply transitive;[|apply ArithmeticDigitBounds.extend_left];apply ArithmeticDigitBounds.extend_left. }
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply (ArithmeticCallEnvelope.enlarge _ _ (ArithmeticRawExponentBudget.exponent Zero (seed w root) (Add Zero (Succ root))));
 [apply ArithmeticRawExponentBudget.monotone,ArithmeticAdditionOrder.right_monotone,ArithmeticSuccessorDeductions.successor_monotone,J|exact Y].
Defined.
Lemma seed_ren w root g:rename_term g (seed w root)=seed (rename_term g w) (rename_term g root).
Proof. unfold seed,ArithmeticNumericEnvelopes.ambient,base;rewrite ArithmeticNumericEnvelopes.exponent_rename;cbn [rename_term];rewrite ArithmeticWorkerBodyRankOneResult.code_rename;reflexivity. Qed.
Lemma state_ren w root j t C E g:rename_formula g (state w root j t C E)=state (rename_term g w) (rename_term g root) (rename_term g j) (rename_term g t) (rename_term g C) (rename_term g E).
Proof. unfold state,entry;cbn [rename_formula rename_term];rewrite !ArithmeticEnvironmentCodeBudget.result_rename,!seed_ren;reflexivity. Qed.
Definition layer O P S m f w root j a b c:=And (ArithmeticFusedSpineAdvance.found O P f a b c)
 (And (ArithmeticFusedSpineContinue.matrix O P S m f a b c)
 (And (state w root (Succ j) b (ext (f 1) a) (ext (f 4) (f 6))) (And (Le (ext (f 1) a) (limit w root)) (Le (ext (f 4) (f 6)) (limit w root))))).
Definition result O P S m f w root j:=exists_block 3 (scope f) (layer (up_parameters 3 O) (ArithmeticWorkerConstructionSetup.up_parameters 3 P) (up_parameters 3 S)
 (up 3 m) (move (fun i=>3+i) f) (up 3 w) (up 3 root) (up 3 j) (Var 2) (Var 1) (Var 0)).
Definition carry G O P S m f w root j (X:derives G (ArithmeticFusedSpineContinue.retained O P S m f))
 (ST:derives G (state w root j (f 7) (f 1) (f 4))) (U:derives G (Le (f 6) (ArithmeticWorkerBodyRankOneResult.code w))):
 derives G (result O P S m f w root j).
Proof.
 pose proof (push 3 (scope f) G _ ST) as PS;unfold raise in PS;rewrite state_ren in PS.
 pose proof (push 3 (scope f) G _ U) as PU;unfold raise in PU;cbn [rename_formula] in PU;rewrite ArithmeticWorkerBodyRankOneResult.code_rename in PU.
 unfold result;eapply (ArithmeticBoundedBlockMapping.map_block 3 (scope f));[|exact X].
 apply and_intro;[eapply and_left;apply here|apply and_intro;[eapply and_right;apply here|]].
 pose (g:=fun i=>3+i). pose (h:=move g f).
 match goal with |-derives ?L _=>pose proof (origin L (up_parameters 3 O) (up_parameters 3 (src P)) (up 3 w) (up 3 root) (up 3 j)
 (h 0) (h 1) (h 2) (h 4) (h 5) (h 7) (h 8) (h 10) (h 11) (h 12) (Var 2) (Var 1) (Var 0) (h 6)
 (under _ _ _ PS) ltac:(eapply and_left;apply here) (under _ _ _ PU)) as B end.
 apply and_intro;[exact B|do 2 eapply and_right;exact (values _ _ _ _ _ _ _ B)].
Defined.
Definition next G I P O N T H z m f w root j S R W V n k E t
 (M:derives G (ArithmeticFusedSpineAdvance.resource I P O N T H z m f))
 (A:derives G (ArithmeticFusedSpineAdvance.earlier O P H z f)) (OP:derives G (ArithmeticFusedSpineAdvance.operation O P T m f))
 (F:derives G (ArithmeticFusedSpineAllowance.fits O (src P) N m f)) (ST:derives G (state w root j (f 7) (f 1) (f 4)))
 (ARG:derives G (ArithmeticFusedRankOneReplaceBound.input S R W V w n k E t (f 6))):
 derives G (result O P N m f w root j).
Proof. exact (carry _ _ _ _ _ _ _ _ _ (ArithmeticFusedSpineAllowance.next _ _ _ _ _ _ _ _ _ _ M A OP F) ST
 (ArithmeticFusedRankOneReplaceBound.bound _ _ _ _ _ _ _ _ _ _ _ ARG)). Defined.
End ArithmeticFusedSpineIteration.
Print Assumptions ArithmeticFusedSpineIteration.reserve.
Print Assumptions ArithmeticFusedSpineIteration.next.
