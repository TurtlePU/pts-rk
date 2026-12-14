(** Terminate a mixed telescope once. The computed results already present
    in the compact worker determine both witnesses produced by the final
    typing row. The resulting packet is the original dependent beta worker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments
 ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax ArithmeticHereditaryFunctionality
 ArithmeticFusedZeroObserved ArithmeticFusedSpineTyping ArithmeticFusedSpineOrigin ArithmeticFusedSpineAdvance ArithmeticFusedMixedAdvance ArithmeticFusedMixedExport
 ArithmeticFusedSpineOperations ArithmeticFusedRawEndpoint ArithmeticFusedMixedTelescope ArithmeticFusedSpineTelescope ArithmeticFusedCompactVariableOrigin
 ArithmeticWorkerConstructionSetup ArithmeticTypedDestinationCarriers ArithmeticFusedWorkerRow ArithmeticFusedWorkerStep ArithmeticFactTransport ArithmeticJointEnvironment
 ArithmeticFusedZeroSelection ArithmeticFusedBinderAssembly ArithmeticUniformRawReplacement ArithmeticCallBounds ArithmeticBinaryConstructors.
Module ArithmeticFusedMixedWorker.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation view:=ArithmeticFusedSpineTyping.observer.
Local Abbreviation size:=ArithmeticUniformRawReplacement.size.
Local Abbreviation pair:=ArithmeticTypedReplacementSyntax.point.
Local Abbreviation run:=ArithmeticTypedReplacementSyntax.result.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation sf N n t u v:=(ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) SubstituteForm [Zero;Zero;n;t;u;v]).
Local Abbreviation inc:=ArithmeticFusedMixedExport.inclusion.
Local Abbreviation wf:=ArithmeticFusedWorkerRow.wf.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition agree G O K J k C n D E t A x X y Y (M:derives G (view K J))
 (B:derives G (replaced K Zero n E t y)) (T:derives G (replaced K Zero n E A Y))
 (F:derives G (pair O J (worker_bound J) (worker_table J) Zero k C n D E t A x X)):derives G (typed J n D y Y).
Proof.
 assert (eqt:derives G (Eq x y)) by (eapply (ArithmeticHereditaryFunctionality.replace_unique _ (ArithmeticFusedBinderAssembly.worker J) Zero n E t);
 [eapply ArithmeticFusedBinderAssembly.functional;get M|get F|eapply (ArithmeticTypedDestinationCarriers.worker _ K J Replace);[get M|get M|get M|get M|exact B]]).
 assert (eqa:derives G (Eq X Y)) by (eapply (ArithmeticHereditaryFunctionality.replace_unique _ (ArithmeticFusedBinderAssembly.worker J) Zero n E A);
 [eapply ArithmeticFusedBinderAssembly.functional;get M|get F|eapply (ArithmeticTypedDestinationCarriers.worker _ K J Replace);[get M|get M|get M|get M|exact T]]).
 apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ F)))];
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact eqt|split;[exact eqa|exact tt]]]].
 - eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ F))))];
 split;[apply eq_reflexivity|split;[exact eqt|exact tt]].
Defined.
Definition typed_end G O K Q J z k C n D E L t A y Y (MO:derives G (conditions O)) (M:derives G (inc K Q)) (V:derives G (view K J))
 (F:derives G (ArithmeticFusedZeroObserved.room O Q J k C n D z L)) (BE:derives G (Le E z)) (WF:derives G (wf Q n D)) (TY:derives G (typing O k C t A))
 (NT:derives G (normal O k t)) (HE:derives G (ArithmeticJointEnvironment.environment O K Q L Zero k C n D E))
 (B:derives G (replaced K Zero n E t y)) (T:derives G (replaced K Zero n E A Y)):derives G (typed J n D y Y).
Proof.
 pose (W:=ArithmeticFusedZeroSelection.width O k n z).
 pose proof (push 2 W G _ V) as PM;unfold raise in PM;rewrite ArithmeticFusedSpineTyping.observer_ren in PM.
 pose proof (push 2 W G _ B) as PB;unfold raise in PB;rewrite replaced_rename in PB.
 pose proof (push 2 W G _ T) as PT;unfold raise in PT;rewrite replaced_rename in PT.
 eapply (eliminate 2 W);[|eapply (ArithmeticFusedZeroObserved.within _ O Q J k C n D z L E t A);
 [exact MO|get M|get V|exact BE|exact F|exact WF|exact TY|exact NT|eapply (ArithmeticFusedMixedExport.join _ O K Q);[exact M|exact HE]]].
 unfold raise;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren.
 eapply (agree _ (up_parameters 2 J) (up_parameters 2 K) (up_parameters 2 J) (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (up 2 t) (up 2 A)
 (Var 1) (Var 0) (up 2 y) (up 2 Y));[apply under;exact PM|apply under;exact PB|apply under;exact PT|apply here].
Defined.
Definition worker G N J z n D Ann t C u y Y (M:derives G (view N J)) (HG:derives G (ArithmeticFusedWorkerStep.guards J z Zero n Ann t C u))
 (BY:derives G (Le y z)) (BC:derives G (Le Y z)) (B:derives G (sf N n t u y)) (T:derives G (sf N n C u Y))
 (TF:derives G (typed J n D y Y)):derives G (ArithmeticFusedWorkerStep.completed J z Zero n D Ann t C u).
Proof.
 assert (SB:derives G (sf J n t u y)) by (eapply (ArithmeticTypedDestinationCarriers.worker _ N J SubstituteForm);[get M|get M|get M|get M|exact B]).
 assert (ST:derives G (sf J n C u Y)) by (eapply (ArithmeticTypedDestinationCarriers.worker _ N J SubstituteForm);[get M|get M|get M|get M|exact T]).
 unfold ArithmeticFusedWorkerStep.completed;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>Y|_=>y end));
 [intros [|[|i]] Hi;try lia;assumption|].
 rewrite ArithmeticFusedWorkerStep.value_subst,parameters_assign,!ArithmeticLocalAssignments.assign_up;cbn [subst_term].
 apply and_intro;[exact SB|apply and_intro;[exact ST|apply and_intro;[|exact TF]]].
 eapply ArithmeticHereditaryConstructors.apply_beta;[eapply (worker_model _ J);get M|exact SB|].
 eapply transitive;[exact (ArithmeticFusedWorkerStep.app_monotone G Zero n Ann t u y z BY)|get HG].
Defined.
Definition finish G P O K Q J N m f a b c (MO:derives G (conditions O)) (M:derives G (inc K Q)) (V:derives G (view K J)) (R:derives G (view N J))
 (F:derives G (ArithmeticFusedSpineAdvance.found O P f a b c)) (EX:derives G (ArithmeticFusedMixedAdvance.next O K Q m f a b c))
 (BE:derives G (Le (ext (f 4) (f 6)) m)) (WF:derives G (wf Q (f 2) (f 3)))
 (FR:derives G (ArithmeticFusedZeroObserved.room O Q J (Succ (f 0)) (ext (f 1) a) (f 2) (f 3) m m))
 (HG:derives G (ArithmeticFusedWorkerStep.guards J (size m) Zero (f 2) (f 9) (f 10) (f 12) (f 6)))
 (B:derives G (sf N (f 2) (f 10) (f 6) (f 13))) (T:derives G (sf N (f 2) (f 12) (f 6) (f 14))):
 derives G (ArithmeticFusedWorkerStep.completed J (size m) Zero (f 2) (f 3) (f 9) (f 10) (f 12) (f 6)).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ EX)) as EG. pose proof (and_right _ _ _ EX) as OUT.
 pose proof (and_left _ _ _ OUT) as RT;pose proof (and_right _ _ _ OUT) as RC.
 eapply (worker _ N J);[exact R|exact HG|get RT|get RC|exact B|exact T|].
 eapply (typed_end _ O K Q J m (Succ (f 0)) (ext (f 1) a) (f 2) (f 3) (ext (f 4) (f 6)) m b c);
 [exact MO|exact M|exact V|exact FR|exact BE|exact WF|get F|get F|exact EG|get RT|get RC].
Defined.
End ArithmeticFusedMixedWorker.
Print Assumptions ArithmeticFusedMixedWorker.finish.
