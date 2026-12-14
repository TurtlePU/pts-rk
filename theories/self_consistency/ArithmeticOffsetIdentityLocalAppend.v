(** Allocate the identity at its original prefix range, then restrict its
    support to the computed child's local range before appending the argument. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticCallBounds ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticStandardBetaBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerConstructionSetup ArithmeticIdentityReplaceSetup ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentCoherenceSyntax ArithmeticOffsetSubstitutionSyntax
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin ArithmeticTypedOffsetPrefix ArithmeticScopeCarrier ArithmeticPrefixTypingSupport
 ArithmeticFusedSpineExtension ArithmeticFusedSpineImages ArithmeticFusedMixedTelescope ArithmeticFusedFutureZeroAppend ArithmeticFusedFutureOffsetEntries
 ArithmeticSupportedEnvironmentSyntax ArithmeticSupportedEnvironmentWidth ArithmeticSupportedAtomicInterpretation ArithmeticJointEnvironment ArithmeticOffsetIdentityEntry ArithmeticOffsetIdentityEnvironment
 ArithmeticOffsetIdentityReplacement ArithmeticOffsetIdentityAllocation ArithmeticOffsetIdentityAppend
 ArithmeticTypingOffsetReamount ArithmeticSupportedEnvironmentReamount ArithmeticOffsetIdentityBudget
 ArithmeticFusedAtomicAppendBudget ArithmeticFusedFutureMapChoice ArithmeticFusedFutureCompactChoice ArithmeticFusedFutureObserverChoice
 ArithmeticFusedFutureBinderActions ArithmeticFusedRankOneReplaySyntax ArithmeticFusedZeroFrameWitnesses ArithmeticCallSyntax ArithmeticHereditaryProgram.
Module ArithmeticOffsetIdentityLocalAppend.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation K:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation pr:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation wr:=ArithmeticWorkerConstructionSetup.rename_parameters.
Local Abbreviation lr:=ArithmeticOffsetEnvironmentSetup.rename_parameters.
Local Abbreviation current:=ArithmeticOffsetIdentityEnvironment.current.
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in getH R].
Local Abbreviation reamount:=ArithmeticTypingOffsetReamount.at_amount.
Local Abbreviation controls:=ArithmeticOffsetIdentityAppend.controls.
Local Abbreviation result:=ArithmeticOffsetIdentityAppend.result.
Definition from_map G O I W L P J N S m b h n C E t T A d D F u V a IT
 (H:derives G (current O I W L P J m h n C E t T d D F))
 (MB:derives G (Le m b)) (GB:derives G (Le (ArithmeticFusedMixedTelescope.get_limit b) (worker_bound (K W))))
 (HA:derives G (Le a (ArithmeticTypingOffsetParameters.amount P)))
 (X:derives G (controls O W L (reamount P a IT) J N b n C A d D u V)):
 derives G (result O S (reamount P a IT) W b n C A d D).
Proof.
 pose proof (ArithmeticOffsetIdentityEnvironment.environment _ O I W L P J S m h n C E t T d D F H) as EN0.
 pose proof (ArithmeticSupportedEnvironmentWidth.environment _ O S P (K W) m b Zero n C (Add n d) D Zero n C (Add n d) D F MB EN0) as EN1.
 pose proof (ArithmeticSupportedEnvironmentReamount.environment _ O S P (K W) b Zero n C (Add n d) D Zero n C (Add n d) D F a IT HA EN1) as EN.
 pose proof (ArithmeticOffsetIdentityEnvironment.images _ O I W L P J m h n C E t T d D F H) as IM.
 assert (ENV:derives G (ArithmeticJointEnvironment.environment O (K W) J b Zero n C (Add n d) D F)).
 { eapply (ArithmeticOffsetIdentityEnvironment.joint _ O S (reamount P a IT) W J b n C d D F);
   [getH X|apply and_intro;[exact EN|exact IM]]. }
 pose proof (ArithmeticOffsetIdentityAppend.inputs_from_environment _ O I W L P (reamount P a IT) J N m b h n C E t T A d D F u V H MB GB X ENV ltac:(getH X)) as IN.
 eapply (ArithmeticOffsetIdentityAppend.result_intro _ O S (reamount P a IT) W b n C A d D (ext F u));[getH IN|].
 apply and_intro.
 - eapply (ArithmeticFusedFutureZeroAppend.append _ O W N J S S (reamount P a IT) b n C (Add n d) D F A u V).
   apply and_intro;[exact IN|apply and_intro;[do 2 eapply and_right;exact EN|getH X]].
 - eapply ArithmeticFusedSpineImages.append;
   [exact (ArithmeticFusedMixedTelescope.worker _ O W N J b n C (Add n d) D F A u V IN)|exact IM|getH X].
Defined.
Definition from_body G O I W L P J N S m b h n C E t T A d D u V a IT
 (H:derives G (ArithmeticOffsetIdentityAllocation.body O I W L P J m h n C E t T d D))
 (MB:derives G (Le m b)) (GB:derives G (Le (ArithmeticFusedMixedTelescope.get_limit b) (worker_bound (K W))))
 (HA:derives G (Le a (ArithmeticTypingOffsetParameters.amount P)))
 (X:derives G (controls O W L (reamount P a IT) J N b n C A d D u V)):
 derives G (result O S (reamount P a IT) W b n C A d D).
Proof.
 pose proof (renaming _ _ Datatypes.S X) as PX;rewrite ArithmeticOffsetIdentityAppend.controls_ren,ArithmeticTypingOffsetReamount.at_amount_rename in PX.
 pose proof (renaming _ _ Datatypes.S HA) as PHA.
 pose proof (renaming _ _ Datatypes.S MB) as PMB.
 pose proof (renaming _ _ Datatypes.S GB) as PGB.
 eapply ex_elim;[exact H|]. unfold shift_formula;rewrite ArithmeticOffsetIdentityAppend.result_ren,ArithmeticTypingOffsetReamount.at_amount_rename.
 eapply (from_map _ (rename_parameters Datatypes.S O) (ArithmeticIdentityReplaceSetup.rename_parameters Datatypes.S I)
 (wr Datatypes.S W) (lr Datatypes.S L) (pr Datatypes.S P) (rename_parameters Datatypes.S J) (rename_parameters Datatypes.S N) (pr Datatypes.S S)
 (shift_term m) (shift_term b) (shift_term h) (shift_term n) (shift_term C) (shift_term E) (shift_term t) (shift_term T) (shift_term A) (shift_term d) (shift_term D) (Var 0) (shift_term u) (shift_term V) (shift_term a) (shift_term IT));
 [eapply and_right;apply here|apply under;exact PMB|apply under;exact PGB|apply under;exact PHA|apply under;exact PX].
Defined.
Definition construct G O I W L P J N S m b h n C t T A d D u V a IT
 (H:derives G (ArithmeticOffsetIdentityEnvironment.basis O I W L P J m h n C t T))
 (BD:derives G (Le d h)) (PF:derives G (ArithmeticTypedOffsetPrefix.state P n C d D))
 (MB:derives G (Le m b)) (GB:derives G (Le (ArithmeticFusedMixedTelescope.get_limit b) (worker_bound (K W))))
 (HA:derives G (Le a (ArithmeticTypingOffsetParameters.amount P)))
 (X:derives G (controls O W L (reamount P a IT) J N b n C A d D u V)):
 derives G (result O S (reamount P a IT) W b n C A d D).
Proof.
 pose proof (renaming _ _ Datatypes.S X) as PX;rewrite ArithmeticOffsetIdentityAppend.controls_ren,ArithmeticTypingOffsetReamount.at_amount_rename in PX.
 pose proof (renaming _ _ Datatypes.S HA) as PHA.
 pose proof (renaming _ _ Datatypes.S MB) as PMB.
 pose proof (renaming _ _ Datatypes.S GB) as PGB.
 eapply ex_elim;[exact (ArithmeticOffsetIdentityAllocation.construct _ O I W L P J m h n C t T d D H BD PF)|].
 unfold shift_formula;rewrite ArithmeticOffsetIdentityAppend.result_ren,ArithmeticTypingOffsetReamount.at_amount_rename.
 eapply (from_body _ (rename_parameters Datatypes.S O) (ArithmeticIdentityReplaceSetup.rename_parameters Datatypes.S I)
 (wr Datatypes.S W) (lr Datatypes.S L) (pr Datatypes.S P) (rename_parameters Datatypes.S J) (rename_parameters Datatypes.S N) (pr Datatypes.S S)
 (shift_term m) (shift_term b) (shift_term h) (shift_term n) (shift_term C) (Var 0) (shift_term t) (shift_term T) (shift_term A) (shift_term d) (shift_term D) (shift_term u) (shift_term V) (shift_term a) (shift_term IT));
 [eapply and_right;apply here|apply under;exact PMB|apply under;exact PGB|apply under;exact PHA|apply under;exact PX].
Defined.
Definition funded G O U W L P J S w credit h n C t T A d D u V a IT
 (MO:derives G (conditions O))
 (F:derives G (ArithmeticFusedFutureCompactChoice.funded L W w h))
 (CH:derives G (ArithmeticFusedFutureObserverChoice.chosen U W P J w (ArithmeticFusedFutureMapChoice.visible w h) credit h))
 (PA:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) w)) (TY:derives G (typing O n C t T))
 (BD:derives G (Le d h)) (PF:derives G (ArithmeticTypedOffsetPrefix.state P n C d D))
 (HA:derives G (Le a (ArithmeticTypingOffsetParameters.amount P)))
 (X:derives G (controls O W L (reamount P a IT) J J
 (ArithmeticFusedAtomicAppendBudget.budget (ArithmeticFusedFutureMapChoice.visible w h)) n C A d D u V)):
 derives G (result O S (reamount P a IT) W
 (ArithmeticFusedAtomicAppendBudget.budget (ArithmeticFusedFutureMapChoice.visible w h)) n C A d D).
Proof.
 assert (RR:derives G (ArithmeticFusedRankOneReplaySyntax.room J (K W) (ArithmeticFusedFutureMapChoice.visible w h))).
 { eapply ArithmeticOffsetIdentityBudget.replay;[exact F|exact CH]. }
 eapply (ArithmeticOffsetIdentityBudget.construct _ O U W L P J w credit h n C t T);[exact MO|exact F|exact CH|exact PA|exact TY|].
 intros H f mv I BI.
 rewrite ArithmeticOffsetIdentityAppend.result_ren,ArithmeticTypingOffsetReamount.at_amount_rename,
 ArithmeticFusedAtomicAppendBudget.budget_ren,ArithmeticFusedFutureMapChoice.visible_ren.
 pose proof (mv _ PF) as PP;rewrite ArithmeticTypedOffsetPrefix.state_rename in PP.
 pose proof (mv _ X) as PX;rewrite ArithmeticOffsetIdentityAppend.controls_ren,ArithmeticTypingOffsetReamount.at_amount_rename,
 ArithmeticFusedAtomicAppendBudget.budget_ren,ArithmeticFusedFutureMapChoice.visible_ren in PX.
 pose proof (mv _ RR) as PR;rewrite ArithmeticFusedRankOneReplaySyntax.room_ren,ArithmeticFusedFutureMapChoice.visible_ren in PR.
 eapply (construct _ (rename_parameters f O) I (wr f W) (lr f L) (pr f P) (rename_parameters f J) (rename_parameters f J) (pr f S)
 (ArithmeticFusedFutureMapChoice.visible (rename_term f w) (rename_term f h))
 (ArithmeticFusedAtomicAppendBudget.budget (ArithmeticFusedFutureMapChoice.visible (rename_term f w) (rename_term f h)))
 (rename_term f h) (rename_term f n) (rename_term f C) (rename_term f t) (rename_term f T) (rename_term f A)
 (rename_term f d) (rename_term f D) (rename_term f u) (rename_term f V) (rename_term f a) (rename_term f IT));
 [exact BI|exact (mv _ BD)|exact PP|apply ArithmeticFusedAtomicAppendBudget.original|exact (ArithmeticFusedAtomicAppendBudget.lookups _ _ _ _ PR)|exact (mv _ HA)|exact PX].
Defined.
End ArithmeticOffsetIdentityLocalAppend.
Print Assumptions ArithmeticOffsetIdentityLocalAppend.construct.
Print Assumptions ArithmeticOffsetIdentityLocalAppend.funded.
