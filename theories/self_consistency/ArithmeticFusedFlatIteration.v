(** The fixed-observer spine step constructs its two outputs while passing the proper-source bound to its successor. *)
From PTSrk.SelfConsistency Require Import ArithmeticFusedFlatAdvance ArithmeticFusedFlatPair ArithmeticFusedFlatPreparation ArithmeticFusedZeroFrameWitnesses ArithmeticFusedSpineIteration ArithmeticFusedSpineTrace ArithmeticFusedSpineReplay ArithmeticFusedSpineTelescope ArithmeticFusedSpineImages ArithmeticSupportedLiftResult ArithmeticJointEnvironment ArithmeticFusedCompactVariableOrigin ArithmeticFusedWorkerRow ArithmeticBinaryConstructors ArithmeticCheckerFacts ArithmeticTypedEnvironmentSyntax ArithmeticIdentityReplaceSetup ArithmeticUniformRawReplacement StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping
 ArithmeticNumericEnvelopes ArithmeticRawExponentBudget ArithmeticEnvironmentCodeBudget ArithmeticCallEnvelope ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup ArithmeticWorkerConstructionSetup ArithmeticWorkerBodyRankOneResult ArithmeticFusedRankOneReplaceBound
 ArithmeticFusedSpineLength ArithmeticFusedSpineOrigin ArithmeticFusedSpineAdvance ArithmeticFusedSpineStep ArithmeticFusedSpineContinue ArithmeticFusedSpineAllowance.
Module ArithmeticFusedFlatIteration.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedSpineLength.ArithmeticFusedSpineLength.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation scope:=ArithmeticFusedSpineContinue.scope.
Local Abbreviation move:=ArithmeticFusedSpineStep.move.
Local Abbreviation resource:=ArithmeticFusedSpineAdvance.resource.
Local Abbreviation earlier:=ArithmeticFusedSpineAdvance.earlier.
Local Abbreviation inputs:=ArithmeticFusedFlatAdvance.inputs.
Local Abbreviation found:=ArithmeticFusedSpineAdvance.found.
Local Abbreviation step:=ArithmeticFusedSpineAdvance.step.
Local Abbreviation room:=ArithmeticFusedSpineAdvance.room.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Lemma inputs_ren O P m f g:rename_formula g (inputs O P m f)=inputs (rename_parameters g O)(ArithmeticWorkerConstructionSetup.rename_parameters g P)(rename_term g m)(move g f).
Proof. unfold inputs,ArithmeticFusedSpineTelescope.context,ArithmeticFusedWorkerRow.wf,Not;cbn [rename_formula];
 rewrite ArithmeticSupportedLiftResult.shifted_rename,!ArithmeticCheckerFacts.fact_rename,ArithmeticJointEnvironment.environment_rename,ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticTypedEnvironmentSyntax.lambda_rename;reflexivity. Qed.
Definition layer O P S N m f w root j a b c:=And (found O P f a b c) (And (ArithmeticFusedSpineTelescope.extended O (src P) m (f 0)(f 1)(f 2)(f 3)(f 4) a (f 6))
 (And (state w root (Succ j) b (ext (f 1) a)(ext (f 4)(f 6))) (ArithmeticFusedFlatPair.result O S N (step m f a b c)))).
Definition result O P S N m f w root j:=exists_block 3 (scope f) (layer (up_parameters 3 O)(ArithmeticWorkerConstructionSetup.up_parameters 3 P)(up_parameters 3 S)(up_parameters 3 N)
 (up 3 m)(move (fun i=>3+i) f)(up 3 w)(up 3 root)(up 3 j)(Var 2)(Var 1)(Var 0)).
Theorem next G I P O S N T z m f w root j (R:derives G (resource I P O S N T z m f)) (OLD:derives G (earlier O P T z f))
 (IN:derives G (inputs O P m f)) (Pay:derives G (ArithmeticFusedFlatPreparation.room N (ArithmeticFusedSpineTrace.data O m)))
 (Fit:derives G (ArithmeticFusedSpineAllowance.fits O (src P) S m f)) (ST:derives G (state w root j (f 7)(f 1)(f 4)))
 (U:derives G (Le (f 6)(ArithmeticWorkerBodyRankOneResult.code w))):derives G (result O P S N m f w root j).
Proof.
 pose proof (ArithmeticFusedSpineReplay.discover G O (src P) T z (f 2)(f 0)(f 1)(f 4)(f 5)(f 7)(f 8)(f 9)(f 10)(f 11)(f 12) ltac:(get R) OLD ltac:(get IN)) as prior.
 pose proof (push 3 (scope f) G _ R) as pr;unfold raise in pr;rewrite ArithmeticFusedSpineContinue.resource_ren in pr.
 pose proof (push 3 (scope f) G _ OLD) as po;unfold raise in po;rewrite ArithmeticFusedSpineContinue.earlier_ren in po.
 pose proof (push 3 (scope f) G _ IN) as pi;unfold raise in pi;rewrite inputs_ren in pi.
 pose proof (push 3 (scope f) G _ Pay) as pp;unfold raise in pp;rewrite ArithmeticFusedFlatPreparation.room_ren,ArithmeticFusedSpineTrace.data_ren in pp.
 pose proof (push 3 (scope f) G _ ST) as ps;unfold raise in ps;rewrite ArithmeticFusedSpineIteration.state_ren in ps.
 pose proof (push 3 (scope f) G _ U) as pu;unfold raise in pu;cbn [rename_formula] in pu;rewrite ArithmeticWorkerBodyRankOneResult.code_rename in pu.
 pose proof (push 3 (scope f) G _ (and_right _ _ _ prior)) as pz;unfold raise in pz;cbn [rename_formula] in pz;rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticUniformRawReplacement.size_rename in pz.
 pose proof (ArithmeticBoundedQuantifierBlocks.fresh 3 (scope f) G _ (ArithmeticFusedSpineAllowance.sufficient _ _ _ _ _ _ Fit)) as pf.
 unfold result;eapply (ArithmeticBoundedBlockMapping.map_block 3 (scope f));[|exact (and_left _ _ _ prior)].
 pose (h:=move (fun i=>3+i) f).
 match goal with |-derives (?A0::?ctx) _=>pose proof (here ctx A0) as fr;
 pose proof (ArithmeticFusedFlatAdvance.advance _ (ArithmeticIdentityReplaceSetup.up_parameters 3 I)(ArithmeticWorkerConstructionSetup.up_parameters 3 P)(up_parameters 3 O)
 (up_parameters 3 S)(up_parameters 3 N)(up_parameters 3 T)(up 3 z)(up 3 m) h (Var 2)(Var 1)(Var 0)
 (under _ _ _ pr)(under _ _ _ po)(under _ _ _ pi)(under _ _ _ pp) fr (under _ _ _ pf) ltac:(apply under;get pz) ltac:(apply under;get pz)) as run end.
 apply and_intro;[exact fr|apply and_intro;[get run|apply and_intro;[|get run]]].
 eapply (origin _ (up_parameters 3 O)(up_parameters 3 (src P))(up 3 w)(up 3 root)(up 3 j)(h 0)(h 1)(h 2)(h 4)(h 5)(h 7)(h 8)(h 10)(h 11)(h 12)(Var 2)(Var 1)(Var 0)(h 6));[apply under;exact ps|exact fr|apply under;exact pu].
Qed.
End ArithmeticFusedFlatIteration.
Print Assumptions ArithmeticFusedFlatIteration.next.
