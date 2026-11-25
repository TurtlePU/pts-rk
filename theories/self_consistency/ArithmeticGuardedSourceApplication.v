(** The two original application rules, including a dependent codomain at
    a neutral head, with a nonlambda operand or a zero formation grade. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticCheckerProgram ArithmeticPairDeductions ArithmeticCallBounds
 ArithmeticGuardedPriceTemplate ArithmeticGuardedArgumentPrice ArithmeticGuardedSourceReserve ArithmeticGuardedArgumentEndpoint ArithmeticGuardedArgumentSelection ArithmeticGuardedArgumentWorker
 ArithmeticSourceModelWitnesses ArithmeticSourceBetaSelection ArithmeticSourceBetaLeafCases ArithmeticSourceBetaCommonRoom ArithmeticSourceLocations ArithmeticSourceTypedEndpoint ArithmeticTypedModelSyntax ArithmeticTermTowerBounds
 ArithmeticSourceStageUse ArithmeticSourceBinderTrip ArithmeticTypedSourceBetaFrame ArithmeticTypedSourceImageBinders ArithmeticTypedSourceImages ArithmeticTypedSourceParallelContractum.
From PTSrk.SelfConsistency Require Import ArithmeticGuardedSourceArgument ArithmeticSourceApplicationObservations ArithmeticSourceApplicationSelection
 ArithmeticSourceBinderOffsets ArithmeticTypedSourceApplicationCases ArithmeticTypedSourceParallelEntries ArithmeticTypedSourceGradeCertificate ArithmeticTypedSourceBoundedSupport
 ArithmeticTypedSourceApplicationWindow ArithmeticTypedSourceReadbackWindow ArithmeticProjectedSourceReserve ArithmeticGuardedCodomain ArithmeticTypedSourceTransfer.
From PTSrk.SelfConsistency Require Import ArithmeticGuardedApplicationFunding.
Module ArithmeticGuardedSourceApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation ti:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation inp:=ArithmeticGuardedArgumentEndpoint.input.
Local Abbreviation endpt:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation obs:=ArithmeticSourceApplicationObservations.observations.
Local Abbreviation fields:=ArithmeticGuardedPriceTemplate.fields.
Local Abbreviation sz:=ArithmeticGuardedArgumentSelection.size.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in get z].
Local Ltac near H:=first [get H|let z:=constr:(and_left _ _ _ H) in get z|let z:=constr:(and_right _ _ _ H) in near z].

Local Abbreviation target:=ArithmeticSourceApplicationSelection.target.
Theorem application G b e mid stop r d h C p w s mode v q j k u z (O:obs G b e mid stop r d h C p w s mode v q j k u z)
 (guard:derives G (Imp (lam (w 2))(Le (w 15) Zero))):derives G (target mode (at_model stop) p w u z).
Proof.
 pose proof (ArithmeticGuardedApplicationFunding.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as paid.
 pose proof (ArithmeticSourceBinderOffsets.application_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as I.
 destruct O as [B D V F H Z].
 destruct B as [ce seg fund en rest rule sb gr orig].
 pose proof (ArithmeticSourceApplicationSelection.input _ _ _ fund) as mp.
 pose proof (conditions_at _ _ _ (and_left _ _ _ en)) as mq.
 pose proof (ArithmeticTypedSourceParallelEntries.selected G (at_model mid) p w mode mp D) as parts.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ D))))) as types.
 destruct mode as [head|].
 - eapply ArithmeticGuardedCodomain.at_destination;[exact mp|exact mq|exact (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ F)|exact paid| |exact (and_right _ _ _ Z)].
   apply and_intro;[exact I|apply and_intro;[exact guard|apply and_intro;get types]].
 - pose proof (ArithmeticSourceApplicationObservations.source_type G (at_model mid) p w None mp D) as ty.
   eapply ArithmeticGuardedArgumentSelection.at_destination;[exact mp|exact mq|exact (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ F)|exact paid| |exact (and_right _ _ _ H)|exact (and_right _ _ _ Z)].
   unfold inp,ArithmeticGuardedArgumentWorker.result;repeat first [exact ty|exact guard|solve [near I]|solve [get types]|solve [get parts]|apply and_intro].
Qed.
End ArithmeticGuardedSourceApplication.
Print Assumptions ArithmeticGuardedSourceApplication.application.
