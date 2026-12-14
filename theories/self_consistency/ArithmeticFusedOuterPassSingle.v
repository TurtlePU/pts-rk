(** Simulation at the physical typed-single root. Comparison models are
    chosen for the actual input, raw graph and independent greedy observer.
    Their sizes do not enter the prescribed destination typing cutoff. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalOperations ArithmeticHereditaryNormalSyntax ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticTypedEnvironmentSyntax
 ArithmeticNormalizedProgram ArithmeticTypedSourceTransfer ArithmeticTypedDestinationCarriers ArithmeticTypedSingleSetup ArithmeticTypedSingleFrame
 ArithmeticFusedOuterPassSingleRaw ArithmeticFusedOuterPassSingleFrame ArithmeticFusedOuterPassLeaves ArithmeticFusedOuterPassInduction
 ArithmeticFusedRawEndpoint ArithmeticFusedZeroModelChoice ArithmeticFusedZeroSelection ArithmeticTypedModelSyntax ArithmeticParallelPassObservation
 ArithmeticParallelPassViewSyntax ArithmeticBinaryConstructors ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedOuterPassSingle.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation one:=(Succ Zero). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation size:=ArithmeticFusedOuterPassSingleRaw.size.
Local Abbreviation seed:=ArithmeticFusedOuterPassSingleFrame.seed. Local Abbreviation work:=ArithmeticFusedOuterPassSingleFrame.work.
Local Abbreviation rawmodel:=ArithmeticFusedOuterPassLeaves.raw_model. Local Abbreviation row:=ArithmeticTypedEnvironmentSyntax.replaced.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation pren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation act:=ArithmeticParallelPassObservation.actual. Local Abbreviation sub:=ArithmeticParallelPassViewSyntax.contracted.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Definition budget P K (p:nat->term) n I U t:=sum [size n I U t;syntax_bound P;normal_bound P;worker_bound P;syntax_bound K;worker_bound K;p 2].
Lemma budget_ren P K p n I U t f:rn f (budget P K p n I U t)=budget (rename_parameters f P) (rename_parameters f K) (pren f p) (rn f n)(rn f I)(rn f U)(rn f t).
Proof. unfold budget,sum;cbn [fold_right rename_term];rewrite ArithmeticFusedOuterPassSingleRaw.size_ren;reflexivity. Qed.
Definition finish G P K p n I U t raw compact seen L T (s:derives G (seed P n I U t)) (mk:derives G (conditions K)) (mp:derives G (frame p))
 (given:derives G (sub p t U raw)) (pass0:derives G (act p n raw seen)) (w:derives G (row K one n (ext I U) t compact))
 (ml:derives G (conditions L)) (mr:derives G (rawmodel L T)) (ss:derives G (Le (budget P K p n I U t) (syntax_bound L)))
 (nn:derives G (Le (budget P K p n I U t)(normal_bound L))) (ww:derives G (Le (budget P K p n I U t)(worker_bound L))):derives G (Eq seen compact).
Proof.
 pose (m:=and_left _ _ _ s).
 assert (sk:derives G (Le (syntax_bound P) (syntax_bound L))) by (eapply transitive;[|exact ss];unfold budget;ArithmeticFusedZeroSelection.pick).
 assert (wk:derives G (Le (worker_bound P) (worker_bound L))) by (eapply transitive;[|exact ww];unfold budget;ArithmeticFusedZeroSelection.pick).
 assert (inc:derives G (ArithmeticTypedSourceTransfer.includes P L)).
 { apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ m)|apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ ml)|apply and_intro;[exact sk|]]].
   eapply transitive;[|exact nn];unfold budget;ArithmeticFusedZeroSelection.pick. }
 pose (push:=ArithmeticTypedDestinationCarriers.worker G P L ArithmeticHereditaryProgram.Push [Zero;n;U;ext I U] m ml sk wk (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ s)))).
 pose (u0:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ s))))).
 pose (nu:=ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal [n;U] inc u0).
 pose (env0:=ArithmeticHereditaryNormalOperations.push_normal G L Zero n U (ext I U) ml nu push).
 apply symmetry;eapply (ArithmeticFusedOuterPassInduction.agree G L T p n (ext I U) t raw compact seen);[exact ml|exact mr|exact mp| | | |apply or_right;exact pass0].
 - eapply ArithmeticFactTransport.transport;[|exact env0];split;[apply ArithmeticAdditionOrder.left_zero|split;[apply eq_reflexivity|exact tt]].
 - eapply (ArithmeticFusedOuterPassSingleRaw.identify G P L T p n I U t raw s ml mr mp sk wk);[| | |exact given].
   all:eapply transitive;[|first [exact ss|exact ww]];unfold budget;ArithmeticFusedZeroSelection.pick.
 - eapply (ArithmeticTypedDestinationCarriers.worker G K L ArithmeticHereditaryProgram.Replace);[exact mk|exact ml| | |exact w].
   all:eapply transitive;[|first [exact ss|exact ww]];unfold budget;ArithmeticFusedZeroSelection.pick.
Defined.
Local Ltac moved m h name law:=pose proof (m _ h) as name;rewrite law in name;try rewrite ArithmeticBinaryConstructors.binary_rename in name.
Definition with_checker G P K p n I U t raw compact seen L (s:derives G (seed P n I U t)) (mk:derives G (conditions K)) (mp:derives G (frame p))
 (g:derives G (sub p t U raw)) (o:derives G (act p n raw seen)) (w:derives G (row K one n (ext I U) t compact)) (ml:derives G (conditions L))
 (ss:derives G (Le (budget P K p n I U t)(syntax_bound L))) (nn:derives G (Le (budget P K p n I U t)(normal_bound L)))
 (ww:derives G (Le (budget P K p n I U t)(worker_bound L))):derives G (Eq seen compact).
Proof.
 eapply (ArithmeticFusedRawEndpoint.model G L (worker_bound L));intros J f move T mr.
 moved move s s0 ArithmeticFusedOuterPassSingleFrame.seed_ren. moved move mk mk0 conditions_rename. moved move ml ml0 conditions_rename.
 moved move mp mp0 ArithmeticParallelPassObservation.frame_rename. moved move g g0 ArithmeticParallelPassViewSyntax.contracted_rename.
 moved move o o0 ArithmeticParallelPassObservation.actual_rename. moved move w w0 ArithmeticTypedEnvironmentSyntax.replaced_rename.
 eapply finish;[exact s0|exact mk0|exact mp0|exact g0|exact o0|exact w0|exact ml0|exact mr| | |].
 all:rewrite <-budget_ren;first [exact (move _ ss)|exact (move _ nn)|exact (move _ ww)].
Defined.
Definition at_rows G P K p n I U t raw compact seen (s:derives G (seed P n I U t)) (mk:derives G (conditions K)) (mp:derives G (frame p))
 (g:derives G (sub p t U raw)) (o:derives G (act p n raw seen)) (w:derives G (row K one n (ext I U) t compact)):derives G (Eq seen compact).
Proof.
 eapply (ArithmeticFusedZeroModelChoice.typed G (budget P K p n I U t));intros J f move R N H A m prices;rewrite budget_ren in m.
 moved move s s0 ArithmeticFusedOuterPassSingleFrame.seed_ren. moved move mk mk0 conditions_rename.
 moved move mp mp0 ArithmeticParallelPassObservation.frame_rename. moved move g g0 ArithmeticParallelPassViewSyntax.contracted_rename.
 moved move o o0 ArithmeticParallelPassObservation.actual_rename. moved move w w0 ArithmeticTypedEnvironmentSyntax.replaced_rename.
 eapply with_checker;[exact s0|exact mk0|exact mp0|exact g0|exact o0|exact w0|exact (ArithmeticTypedModelSyntax.ready _ _ _ _ _ _ m)|
 apply ArithmeticTypedModelSyntax.syntax_cover|apply ArithmeticTypedModelSyntax.normal_cover|apply reflexive].
Defined.
Definition simulation G H K p n D A U a av I t T (mh:derives G (ArithmeticTypedSingleSetup.conditions H)) (mk:derives G (conditions K))
 (mp:derives G (frame p)) (fr:derives G (ArithmeticTypedSingleFrame.frame H one n D A U a av I))
 (ty:derives G (ArithmeticTypedEnvironmentSyntax.typing (ArithmeticTypedSingleSetup.source H) (Succ n) (ext D A) t T)):
 forall J f,mv G J f->forall raw compact seen,
 derives J (sub (pren f p)(rn f t)(rn f U)raw)->derives J (act (pren f p)(rn f n)raw seen)->
 derives J (row (rename_parameters f K) one (rn f n)(rn f (ext I U))(rn f t)compact)->derives J (Eq seen compact).
Proof.
 pose (s:=ArithmeticFusedOuterPassSingleFrame.physical _ _ _ _ _ _ _ _ _ _ _ mh fr ty).
 intros J f move raw compact seen g o w;rewrite ArithmeticBinaryConstructors.binary_rename in w.
 moved move s s0 ArithmeticFusedOuterPassSingleFrame.seed_ren. moved move mk mk0 conditions_rename. moved move mp mp0 ArithmeticParallelPassObservation.frame_rename.
 exact (at_rows _ _ _ _ _ _ _ _ _ _ _ s0 mk0 mp0 g o w).
Defined.
End ArithmeticFusedOuterPassSingle.
Print Assumptions ArithmeticFusedOuterPassSingle.simulation.
