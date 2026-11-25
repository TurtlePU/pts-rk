(** Finish a complete mixed telescope at its existing typing observer.
    Worker operations and normal environment facts transfer monotonically;
    this does not retype any stored image in a restricted observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula ArithmeticBoundedBlockMapping ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticJointEnvironment ArithmeticTypedDestinationCarriers
 ArithmeticFusedWorkerRow ArithmeticFusedZeroObserved ArithmeticTypedReplacementSyntax ArithmeticFusedMixedTelescope ArithmeticFusedCompactVariableOrigin.
Module ArithmeticFusedMixedExport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation value:=ArithmeticJointEnvironment.value.
Local Abbreviation witness:=ArithmeticJointEnvironment.witness.
Local Abbreviation environment:=ArithmeticJointEnvironment.environment.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition inclusion K Q:=And (conditions K) (And (conditions Q) (And (Le (syntax_bound K) (syntax_bound Q)) (And (Le (worker_bound K) (worker_bound Q))
 (And (Le (normal_bound K) (normal_bound Q)) (Le (entry_bound K) (entry_bound Q)))))).
Lemma inclusion_ren K Q g:rename_formula g (inclusion K Q)=inclusion (rename_parameters g K) (rename_parameters g Q).
Proof. unfold inclusion;cbn [rename_formula];rewrite !conditions_rename;reflexivity. Qed.
Definition entry G O K Q r k C n D E i A u X (M:derives G (inclusion K Q)) (H:derives G (value O K Q r k C n D E i A u X)):
 derives G (value O Q Q r k C n D E i A u X).
Proof.
 apply and_intro;[eapply (ArithmeticTypedDestinationCarriers.worker _ K Q EnvGet);[get M|get M|get M|get M|get H]|].
 apply and_intro;[eapply (ArithmeticTypedDestinationCarriers.worker _ K Q Replace);[get M|get M|get M|get M|get H]|].
 do 2 eapply and_right;exact H.
Defined.
Definition one G O K Q L r k C n D E i A (M:derives G (inclusion K Q)) (H:derives G (witness O K Q L r k C n D E i A)):
 derives G (witness O Q Q L r k C n D E i A).
Proof.
 pose proof (push 2 L G _ M) as PM;unfold raise in PM;rewrite inclusion_ren in PM.
 unfold witness in *;eapply (ArithmeticBoundedBlockMapping.map_block 2 L);[|exact H].
 eapply (entry _ (up_parameters 2 O) (up_parameters 2 K) (up_parameters 2 Q));[apply under;exact PM|apply here].
Defined.
Definition join G O K Q L r k C n D E (M:derives G (inclusion K Q)) (H:derives G (environment O K Q L r k C n D E)):
 derives G (environment O Q Q L r k C n D E).
Proof.
 apply and_intro;[eapply (ArithmeticTypedDestinationCarriers.worker _ K Q EnvScope);[get M|get M|get M|get M|get H]|].
 apply and_intro;[eapply (ArithmeticTypedDestinationCarriers.normal_environment _ K Q);[get M|get M|get M|get M|get M|get H]|].
 pose proof (push 2 (syntax_bound O) G _ M) as PM;unfold raise in PM;rewrite inclusion_ren in PM.
 pose proof (push 2 (syntax_bound O) G _ H) as PH;unfold raise in PH;rewrite ArithmeticJointEnvironment.environment_rename in PH.
 apply introduce,imp_intro,imp_intro;eapply (one _ (up_parameters 2 O) (up_parameters 2 K) (up_parameters 2 Q));[apply under,under;exact PM|].
 eapply (ArithmeticJointEnvironment.use _ (up_parameters 2 O) (up_parameters 2 K) (up_parameters 2 Q));[apply under,under;exact PH|apply under,here|apply here].
Defined.
Definition run G O K Q J k C n D E L t A (MO:derives G (conditions O)) (M:derives G (inclusion K Q)) (MJ:derives G (conditions J))
 (F:derives G (ArithmeticFusedZeroObserved.room O Q J k C n D E L)) (WF:derives G (ArithmeticFusedWorkerRow.wf Q n D))
 (TY:derives G (typing O k C t A)) (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O k t)) (HE:derives G (environment O K Q L Zero k C n D E)):
 derives G (ArithmeticFusedZeroObserved.answer O J k C n D E t A).
Proof. eapply (ArithmeticFusedZeroObserved.run _ O Q J);[exact MO|get M|exact MJ|exact F|exact WF|exact TY|exact NF|eapply join;[exact M|exact HE]]. Defined.
End ArithmeticFusedMixedExport.
Print Assumptions ArithmeticFusedMixedExport.join.
Print Assumptions ArithmeticFusedMixedExport.run.
