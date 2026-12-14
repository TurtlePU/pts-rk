(** Successive application along one original rank-one spine. Its previous
    whole observations locate proper original subterms. Compare both later
    substitutions, extend the same local environment, and retain the actual
    new flat observations. A single numerical room premise selects a fixed
    destination before the original domain has been inspected. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticCallSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerConstructionSetup ArithmeticIdentityReplaceSetup ArithmeticFusedSpineReplay ArithmeticFusedSpineTelescope ArithmeticFusedSpineExtension ArithmeticFusedSpineImages
 ArithmeticFusedSpineTyping ArithmeticFusedSpineOrigin ArithmeticFusedSpineAdvance ArithmeticFusedSpineStep ArithmeticFusedSpineHead ArithmeticFusedSpineComparison ArithmeticFusedSpineTrace
 ArithmeticFusedZeroReentry ArithmeticFusedZeroVisibleBudget ArithmeticFusedZeroApplicationClosure ArithmeticFusedZeroObserved ArithmeticScopeCarrier ArithmeticUniformRawReplacement
 ArithmeticSupportedLiftResult ArithmeticFusedCompactVariableOrigin ArithmeticFusedWorkerRow ArithmeticJointEnvironment ArithmeticBinaryConstructors.
Module ArithmeticFusedSpineContinue.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation upI:=ArithmeticIdentityReplaceSetup.rename_parameters.
Local Abbreviation upP:=ArithmeticWorkerConstructionSetup.rename_parameters.
Local Abbreviation move:=ArithmeticFusedSpineStep.move.
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation resource:=ArithmeticFusedSpineAdvance.resource.
Local Abbreviation earlier:=ArithmeticFusedSpineAdvance.earlier.
Local Abbreviation operation:=ArithmeticFusedSpineAdvance.operation.
Local Abbreviation found:=ArithmeticFusedSpineAdvance.found.
Local Abbreviation step:=ArithmeticFusedSpineAdvance.step.
Local Abbreviation room:=ArithmeticFusedSpineAdvance.room.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Lemma replay_ren O K T w g:rename_formula g (ArithmeticFusedSpineReplay.resources O K T w)=ArithmeticFusedSpineReplay.resources (rename_parameters g O) (rename_parameters g K) (rename_parameters g T) (rename_term g w).
Proof. unfold ArithmeticFusedSpineReplay.resources;cbn [rename_formula];rewrite ArithmeticFusedSpineTyping.observer_ren,conditions_rename,ArithmeticScopeCarrier.scope_limit_rename,
 ArithmeticFusedZeroApplicationClosure.both_rename,ArithmeticFusedZeroReentry.reserve_rename,ArithmeticFusedSpineHead.room_ren;reflexivity. Qed.
Lemma resource_ren I P O S N T w m f g:rename_formula g (resource I P O S N T w m f)=resource (upI g I) (upP g P) (rename_parameters g O) (rename_parameters g S)
 (rename_parameters g N) (rename_parameters g T) (rename_term g w) (rename_term g m) (move g f).
Proof. unfold resource;cbn [rename_formula];rewrite replay_ren,ArithmeticFusedSpineComparison.resources_ren,ArithmeticFusedSpineTrace.resources_ren,ArithmeticFusedSpineTelescope.support_ren,
 ArithmeticFusedSpineTyping.observer_ren,ArithmeticScopeCarrier.scope_limit_rename,ArithmeticUniformRawReplacement.size_rename;
 unfold ArithmeticFusedSpineTelescope.get_limit,query;rewrite !ArithmeticCallSyntax.invoke_rename;cbn [map rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma earlier_ren O P T w f g:rename_formula g (earlier O P T w f)=earlier (rename_parameters g O) (upP g P) (rename_parameters g T) (rename_term g w) (move g f).
Proof. unfold earlier,ArithmeticFusedSpineReplay.history,ArithmeticFusedSpineExtension.state,ArithmeticFusedZeroVisibleBudget.fields;cbn [rename_formula];
 rewrite typing_rename,ArithmeticHereditaryNormalSyntax.normal_rename,scoped_rename,ArithmeticHereditaryNormalSyntax.environment_rename,ArithmeticFusedSpineImages.images_ren,
 !replaced_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma operation_ren O P N m f g:rename_formula g (operation O P N m f)=operation (rename_parameters g O) (upP g P) (rename_parameters g N) (rename_term g m) (move g f).
Proof. unfold operation,ArithmeticFusedSpineTelescope.context,ArithmeticFusedWorkerRow.wf,Not;cbn [rename_formula];rewrite ArithmeticSupportedLiftResult.shifted_rename,!ArithmeticCheckerFacts.fact_rename,
 ArithmeticJointEnvironment.environment_rename,ArithmeticFusedCompactVariableOrigin.typed_ren,lambda_rename,!ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Definition scope (f:nat->term):=Add (f 7) (f 8).
Definition matrix O P S m (f:nat->term) a b c:=And (ArithmeticFusedSpineTelescope.extended O (src P) m (f 0) (f 1) (f 2) (f 3) (f 4) a (f 6))
 (ArithmeticFusedSpineStep.carried S (step m f a b c)).
Definition candidate O P S m f a b c:=And (found O P f a b c) (Imp (room O (src P) S m f a) (matrix O P S m f a b c)).
Definition selected O P S m f:=exists_block 3 (scope f) (candidate (up_parameters 3 O) (ArithmeticWorkerConstructionSetup.up_parameters 3 P) (up_parameters 3 S)
 (up 3 m) (move (fun i=>3+i) f) (Var 2) (Var 1) (Var 0)).
Definition allowance O P S m f:=alls 3 (scope f) (room (up_parameters 3 O) (src (ArithmeticWorkerConstructionSetup.up_parameters 3 P)) (up_parameters 3 S)
 (up 3 m) (move (fun i=>3+i) f) (Var 2)).
Definition retained O P S m f:=exists_block 3 (scope f) (And (found (up_parameters 3 O) (ArithmeticWorkerConstructionSetup.up_parameters 3 P)
 (move (fun i=>3+i) f) (Var 2) (Var 1) (Var 0)) (matrix (up_parameters 3 O) (ArithmeticWorkerConstructionSetup.up_parameters 3 P) (up_parameters 3 S)
 (up 3 m) (move (fun i=>3+i) f) (Var 2) (Var 1) (Var 0))).
Definition locate G I P O S N T w m f (R:derives G (resource I P O S N T w m f)) (H:derives G (earlier O P T w f)) (OP:derives G (operation O P N m f)):
 derives G (selected O P S m f).
Proof.
 pose proof (ArithmeticFusedSpineReplay.discover G O (src P) T w (f 2) (f 0) (f 1) (f 4) (f 5) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12) ltac:(get R) H ltac:(get OP)) as OLD.
 pose proof (push 3 (scope f) G _ R) as PR;unfold raise in PR;rewrite resource_ren in PR.
 pose proof (push 3 (scope f) G _ H) as PH;unfold raise in PH;rewrite earlier_ren in PH.
 pose proof (push 3 (scope f) G _ OP) as PP;unfold raise in PP;rewrite operation_ren in PP.
 pose proof (push 3 (scope f) G _ (and_right _ _ _ OLD)) as BB;unfold raise in BB;cbn [rename_formula] in BB;
 rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticUniformRawReplacement.size_rename in BB.
 unfold selected;eapply (ArithmeticBoundedBlockMapping.map_block 3 (scope f));[|exact (and_left _ _ _ OLD)].
 apply and_intro;[apply here|apply imp_intro].
 eapply (ArithmeticFusedSpineAdvance.advance _ (ArithmeticIdentityReplaceSetup.up_parameters 3 I) (ArithmeticWorkerConstructionSetup.up_parameters 3 P) (up_parameters 3 O)
 (up_parameters 3 S) (up_parameters 3 N) (up_parameters 3 T) (up 3 w) (up 3 m) (move (fun i=>3+i) f) (Var 2) (Var 1) (Var 0));
 [do 2 apply under;exact PR|do 2 apply under;exact PH|do 2 apply under;exact PP|apply under,here|apply here|do 2 apply under;get BB|do 2 apply under;get BB].
Defined.
Definition next G I P O S N T w m f (R:derives G (resource I P O S N T w m f)) (H:derives G (earlier O P T w f)) (OP:derives G (operation O P N m f))
 (B:derives G (allowance O P S m f)):derives G (retained O P S m f).
Proof.
 unfold retained;eapply (ArithmeticBoundedBlockMapping.map_block 3 (scope f));[|exact (locate _ _ _ _ _ _ _ _ _ _ R H OP)].
 apply and_intro;[eapply and_left;apply here|]. eapply imp_elim;[eapply and_right;apply here|apply under;exact (ArithmeticBoundedQuantifierBlocks.fresh 3 (scope f) G _ B)].
Defined.
Definition typing G I P O S N T w m f (R:derives G (resource I P O S N T w m f)) (H:derives G (earlier O P T w f)) (OP:derives G (operation O P N m f))
 (B:derives G (allowance O P S m f)):derives G (ArithmeticFusedCompactVariableOrigin.typed S (f 2) (f 3) (f 13) (f 14)).
Proof. eapply (eliminate 3 (scope f));[|exact (next _ _ _ _ _ _ _ _ _ _ R H OP B)];unfold raise;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren.
 do 4 eapply and_right;apply here. Defined.
End ArithmeticFusedSpineContinue.
Print Assumptions ArithmeticFusedSpineContinue.locate.
Print Assumptions ArithmeticFusedSpineContinue.next.
