(** Both application source rules pay the guarded substitutions in the
    prescribed checker. The underlying type may exceed the subject code. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticCheckerProgram ArithmeticPairDeductions ArithmeticCallBounds
 ArithmeticGuardedPriceTemplate ArithmeticGuardedArgumentPrice ArithmeticGuardedSourceReserve ArithmeticGuardedArgumentEndpoint ArithmeticGuardedArgumentSelection ArithmeticGuardedArgumentWorker
 ArithmeticSourceModelWitnesses ArithmeticSourceBetaSelection ArithmeticSourceBetaLeafCases ArithmeticSourceBetaCommonRoom ArithmeticSourceLocations ArithmeticSourceTypedEndpoint ArithmeticTypedModelSyntax ArithmeticTermTowerBounds
 ArithmeticSourceStageUse ArithmeticSourceBinderTrip ArithmeticTypedSourceBetaFrame ArithmeticTypedSourceImageBinders ArithmeticTypedSourceImages ArithmeticTypedSourceParallelContractum.
From PTSrk.SelfConsistency Require Import ArithmeticGuardedSourceArgument ArithmeticSourceApplicationObservations ArithmeticSourceApplicationSelection
 ArithmeticSourceBinderOffsets ArithmeticTypedSourceApplicationCases ArithmeticTypedSourceParallelEntries ArithmeticTypedSourceGradeCertificate ArithmeticTypedSourceBoundedSupport
 ArithmeticTypedSourceApplicationWindow ArithmeticTypedSourceReadbackWindow ArithmeticProjectedSourceReserve ArithmeticTypedSourceTransfer.
Module ArithmeticGuardedApplicationFunding.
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

Local Abbreviation sub:=ArithmeticTypedSourceParallelEntries.subject.
Local Abbreviation funded:=ArithmeticGuardedArgumentSelection.funded.
Definition price G P n D A t C U c v (U0:derives G (ti P n D U A))(T:derives G (ti P (Succ n)(xt D A) C (srt c)))(nt:derives G (nm P (Succ n) t))(nc:derives G (nm P (Succ n) C))(S0:derives G (Le (syntax_bound P) v))(N:derives G (Le (normal_bound P) v)):
 derives G (Le (sz P n D A t C U c)(it 4781 v)).
Proof.
 rewrite <- ArithmeticGuardedArgumentPrice.height_quote;apply ArithmeticGuardedPriceTemplate.bound.
 pose (cb:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound G (normal_table P)(Succ(normal_bound P))(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [Succ n;xt D A;C;srt c] i T)).
 pose (ub:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound G (normal_table P)(Succ(normal_bound P))(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;D;U;A] i U0)).
 intros [|[|[|[|[|[|[|[|[|i]]]]]]]]];cbn [fields nth].
 - exact S0.
 - exact N.
 - eapply transitive;[exact (ub 0)|exact N].
 - eapply transitive;[exact (ub 1)|exact N].
 - eapply transitive;[exact (ub 3)|exact N].
 - eapply transitive;[exact (ArithmeticGuardedSourceArgument.term_bound G P (Succ n) t nt)|exact N].
 - eapply transitive;[exact (ArithmeticGuardedSourceArgument.term_bound G P (Succ n) C nc)|exact N].
 - eapply transitive;[exact (ub 2)|exact N].
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|eapply transitive;[exact (cb 3)|exact N]].
 - destruct i;apply zero.
Qed.

Definition available G b e mid stop r d h C p w s mode v q j k u z (O:obs G b e mid stop r d h C p w s mode v q j k u z):
 derives G (funded (at_model stop)(sz (at_model mid)(p 0)(p 1)(w 10)(sub mode w)(w 11)(w 2)(w 16))).
Proof.
 pose proof (ArithmeticSourceBinderOffsets.application_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as I.
 destruct O as [B D V F H Z].
 pose proof (ArithmeticSourceApplicationSelection.window _ _ _ _ _ _ _ _ _ _ _ _ _ 1178 ltac:(lia) B D) as win.
 destruct B as [ce seg fund en rest rule sb gr orig].
 pose proof (ArithmeticSourceApplicationSelection.input _ _ _ fund) as mp.
 pose proof (ArithmeticTypedSourceParallelEntries.selected G (at_model mid) p w mode mp D) as parts.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ D))))) as types.
 pose proof (ArithmeticTypedSourceReadbackWindow.costs _ _ _ _ _ _ seg fund en win V) as costs.
 pose proof (price G (at_model mid)(p 0)(p 1)(w 10)(sub mode w)(w 11)(w 2)(w 16) v (and_left _ _ _ (and_left _ _ _ I)) ltac:(get types) ltac:(get parts) ltac:(get parts) ltac:(get costs) ltac:(get costs)) as bill.
 pose proof (ArithmeticGuardedSourceReserve.application G (78+4781) ltac:(apply PeanoNat.Nat.leb_le;vm_compute;reflexivity) b e mid stop r d h C p (Succ(w 15)) rule seg fund en rest
 ltac:(eapply and_left;eapply ArithmeticTypedSourceGradeCertificate.product;[exact mp|apply ArithmeticTypedSourceBoundedSupport.same_context;exact mp|exact D|exact gr])) as paid.
 pose proof (ArithmeticProjectedSourceReserve.price 4781 (78+4781) ltac:(lia) _ _ _ _ _ _ seg en paid V) as seed0.
 pose proof (ArithmeticGuardedSourceArgument.funded _ _ _ _ seed0) as bb.
 apply and_intro;[|apply and_intro];eapply transitive;[exact bill|get bb|exact bill|get bb|exact bill|get bb].
Qed.
End ArithmeticGuardedApplicationFunding.
Print Assumptions ArithmeticGuardedApplicationFunding.available.
