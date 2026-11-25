(** Recover the input for the next application of the same retained function.
    Its environment shift is constructed in the same compact worker. The
    displayed budget depends on the entering width and original root. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedMixedCompletion ArithmeticFusedMixedWorker ArithmeticFusedMixedAdvance ArithmeticFusedMixedTelescope ArithmeticFusedSpineAdvance ArithmeticFusedSpineOrigin
 ArithmeticFusedSpineStep ArithmeticFusedSpineTyping ArithmeticFusedSpineLength ArithmeticWorkerBodyRankOneResult ArithmeticFusedSpineReplay ArithmeticFusedSpineImages
 ArithmeticFusedSpineExtension ArithmeticFusedSpineTelescope ArithmeticFusedSpineOperations ArithmeticFusedRawEndpoint ArithmeticFusedZeroVisibleBudget ArithmeticFusedRankOneReplaceBound
 ArithmeticFixedPolynomialEnvironmentShift ArithmeticPolynomialEnvironmentSyntax ArithmeticWorkerRootBounds ArithmeticTypedDestinationCarriers ArithmeticWorkerConstructionSetup
 ArithmeticFusedCompactVariableOrigin ArithmeticJointEnvironment ArithmeticCallBounds ArithmeticBinaryConstructors.
Module ArithmeticFusedMixedRecurrence.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation view:=ArithmeticFusedSpineTyping.observer.
Local Abbreviation stage:=ArithmeticFusedSpineLength.state.
Local Abbreviation found:=ArithmeticFusedSpineAdvance.found.
Local Abbreviation moved:=ArithmeticFusedMixedAdvance.next.
Local Abbreviation total:=ArithmeticFusedSpineLength.limit.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation code:=ArithmeticWorkerBodyRankOneResult.code.
Local Abbreviation hist:=ArithmeticFusedSpineReplay.history.
Local Abbreviation fields:=ArithmeticFusedZeroVisibleBudget.fields.
Local Abbreviation state:=ArithmeticFusedSpineExtension.state.
Local Abbreviation images:=ArithmeticFusedSpineImages.images.
Local Abbreviation env:=ArithmeticJointEnvironment.environment.
Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation shift_proof K n k E:=(ArithmeticPolynomialEnvironmentSyntax.certificate (worker_bound K) (worker_table K) n k E).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition span (f:nat->term) z:=Le (Add (f 0) (f 7)) z.
Definition room K w root z:=And (Le (total w root) z) (And (Le (ArithmeticWorkerRootBounds.source_original z) (syntax_bound K))
 (Le (ArithmeticWorkerRootBounds.source_worker z) (worker_bound K))).
Definition depth G k t b z (B:derives G (Le (Succ b) t)) (H:derives G (Le (Add k t) z)):derives G (Le (Add (Succ k) b) z).
Proof. eapply transitive;[|exact H]. eapply left_equality;[apply symmetry,ArithmeticSuccessorDeductions.left_successor|].
 eapply left_equality;[apply arithmetic,addition_successor|apply ArithmeticAdditionOrder.right_monotone;exact B]. Defined.
Definition following O K Q T z m w root j (f:nat->term) a b c:=let k:=Succ (f 0) in let C:=ext (f 1) a in let n:=f 2 in let E:=ext (f 4) (f 6) in
 And (hist O K T z n k C E b c (f 13) (f 14)) (And (env O K Q m Zero k C n (f 3) E)
 (And (shift_proof K n k E) (And (stage w root (Succ j) b C E) (Le (Add k b) z)))).
Definition reuse G O K Q T z m w root j f a b c (M:derives G (view K T)) (B:derives G (room K w root z))
 (H:derives G (fields z (f 2) (f 0) (f 4) (f 7) (f 8))) (ST:derives G (stage w root j (f 7) (f 1) (f 4)))
 (U:derives G (Le (f 6) (code w))) (L:derives G (span f z)) (F:derives G (ArithmeticFusedSpineOrigin.fields O K (f 0) (f 1) (f 2) (f 4) (f 5) (f 7) (f 8) (f 10) (f 11) (f 12) a b c))
 (X:derives G (moved O K Q m f a b c)):derives G (following O K Q T z m w root j f a b c).
Proof.
 pose (k:=Succ (f 0));pose (C:=ext (f 1) a);pose (E:=ext (f 4) (f 6)).
 assert (MK:derives G (conditions K)) by (get M).
 pose proof (ArithmeticFusedSpineLength.origin G O K w root j (f 0) (f 1) (f 2) (f 4) (f 5) (f 7) (f 8) (f 10) (f 11) (f 12) a b c (f 6) ST F U) as ST'.
 pose proof (ArithmeticFusedSpineLength.values G w root (Succ j) b C E ST') as BJ.
 pose proof (depth G (f 0) (f 7) b z ltac:(get F) L) as SZ.
 assert (BE:derives G (Le E z)) by (eapply transitive with (t:=total w root);[get BJ|get B]).
 assert (BK:derives G (Le k z)) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact SZ]).
 assert (EV:derives G (env O K Q m Zero k C (f 2) (f 3) E)) by (get (and_left _ _ _ X)).
 assert (IM:derives G (images K k E)) by (get (and_left _ _ _ X)).
 pose proof (and_right _ _ _ X) as OUT. pose proof (and_left _ _ _ OUT) as Y;pose proof (and_right _ _ _ OUT) as Z.
 assert (SH:derives G (shift_proof K (f 2) k E)).
 { eapply ArithmeticFixedPolynomialEnvironmentShift.construct;[exact (original_model _ K MK)|exact (worker_model _ K MK)|
 eapply transitive;[eapply (ArithmeticWorkerRootBounds.original_bound G z);[get H|exact BK|exact BE]|get B]|
 eapply transitive;[eapply (ArithmeticWorkerRootBounds.worker_bound G z);[get H|exact BK|exact BE]|get B]|get EV]. }
 unfold following;fold k C E. apply and_intro;[|apply and_intro;[exact EV|apply and_intro;[exact SH|apply and_intro;[exact ST'|exact SZ]]]].
 unfold hist;apply and_intro;[get F|apply and_intro;[get F|apply and_intro;[apply and_intro;get EV|apply and_intro;[exact IM|]]]].
 apply and_intro.
 - unfold fields;apply and_intro;[get H|apply and_intro;[exact BK|apply and_intro;[exact BE|apply and_intro]]].
   + eapply transitive with (t:=f 7);[apply ArithmeticCallBounds.forget_successor;get F|get H].
   + eapply transitive with (t:=f 8);[apply ArithmeticCallBounds.forget_successor;get F|get H].
 - apply and_intro;eapply (ArithmeticTypedDestinationCarriers.worker _ K T ArithmeticHereditaryProgram.Replace);
   [get M|get M|get M|get M|get Y|get M|get M|get M|get M|get Z].
Defined.
Definition at_argument G O K Q T z m w root j f a b c S R W V n k E t
 (M:derives G (view K T)) (B:derives G (room K w root z)) (H:derives G (fields z (f 2) (f 0) (f 4) (f 7) (f 8)))
 (ST:derives G (stage w root j (f 7) (f 1) (f 4))) (U:derives G (ArithmeticFusedRankOneReplaceBound.input S R W V w n k E t (f 6)))
 (L:derives G (span f z)) (F:derives G (ArithmeticFusedSpineOrigin.fields O K (f 0) (f 1) (f 2) (f 4) (f 5) (f 7) (f 8) (f 10) (f 11) (f 12) a b c))
 (X:derives G (moved O K Q m f a b c)):derives G (following O K Q T z m w root j f a b c).
Proof. eapply reuse;[exact M|exact B|exact H|exact ST|exact (ArithmeticFusedRankOneReplaceBound.bound _ _ _ _ _ _ _ _ _ _ _ U)|exact L|exact F|exact X]. Defined.
End ArithmeticFusedMixedRecurrence.
Print Assumptions ArithmeticFusedMixedRecurrence.at_argument.
