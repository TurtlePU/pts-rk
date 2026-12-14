(** A rank-one compact singleton identifies the actual last sweep of the
    firing-time raw image even if its substituent was still reducing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticFusedOuterPassSingleFrame ArithmeticFusedOuterPassSingle ArithmeticGuardedSweepSingleton ArithmeticTypedDestinationCarriers
 ArithmeticTypedSourceSubstitutionExposure ArithmeticProjectedRawInput ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroSelection
 ArithmeticFusedHigherSweepFresh ArithmeticFusedHigherSweepSubstitution ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticCallSyntax
 ArithmeticAuxiliaryScope ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticGuardedSubstitutionSweep ArithmeticDomainSyntax ArithmeticFusedHigherSweepModels ArithmeticBinaryConstructors.
Module ArithmeticFusedHigherSweepWorker.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move. Local Abbreviation seed:=ArithmeticFusedOuterPassSingleFrame.seed. Local Abbreviation sub:=ArithmeticParallelPassViewSyntax.contracted.
Local Abbreviation wr:=ArithmeticTypedEnvironmentSyntax.replaced. Local Abbreviation sf:=ArithmeticFusedOuterPassSingleFrame.work. Local Abbreviation ext:=(binary GExtend).
Local Abbreviation one:=(Succ Zero).
Local Ltac sent m h rule:=let e:=fresh in pose proof (m _ h) as e;rewrite rule in e;exact e.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in field a].
Definition scoped G P n y goal (mp:derives G (conditions P))(ny:derives G (nf P n y))
 (use:forall J f,mv G J f->sc J (rn f n)(rn f y)->derives J (rename_formula f goal)):derives G goal.
Proof.
 pose (W:=Add (syntax_bound P)(invoke Scope [n;y])).
 eapply (ArithmeticProjectedRawInput.fresh G W);intros J f R m mr;apply (use J f m);exists (rn f W),R;split;[exact mr|].
 pose proof (m _ mp) as mm;rewrite conditions_rename in mm;pose proof (m _ ny) as nn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nn.
 eapply (ArithmeticAuxiliaryScope.normal_scope J true _ _ _ _ _ _ (rn f n)(rn f y));[apply ArithmeticAdditionCancellation.extend_right|exact (original_model _ _ mm)|exact mr|exact (normal_model _ _ mm)|exact nn|].
 unfold W;cbn [rename_term];rewrite ArithmeticCallSyntax.invoke_rename;apply ArithmeticDigitBounds.extend_left.
Defined.
Definition selected G P p s n I t x y a z v (S:derives G (seed P n I y t))(mp:derives G (frame p))(ms:derives G (frame s))
 (sx:sc G n x)(sy:sc G n y)(edge:derives G (actual s n x y))(original:derives G (sub p t x a))(digit:derives G (actual p n a z))
 (worker:derives G (wr P one n (ext I y)t v)):derives G (Eq z v).
Proof.
 pose (mm:=and_left _ _ _ S).
 assert (st:sc G (Succ n)t) by (exists (syntax_bound P),(syntax_table P);split;[exact (original_model _ _ mm)|field S]).
 eapply (ArithmeticFusedHigherSweepFresh.choose G n t y _ st sy);intros J f q b w m qm raw actual0.
 pose proof (m _ S) as s0;rewrite ArithmeticFusedOuterPassSingleFrame.seed_ren in s0.
 pose proof (m _ mm) as m0;rewrite conditions_rename in m0;pose proof (m _ worker) as w0;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename,ArithmeticBinaryConstructors.binary_rename in w0.
 pose (identified:=ArithmeticFusedOuterPassSingle.at_rows J (rename_parameters f P)(rename_parameters f P)q (rn f n)(rn f I)(rn f y)(rn f t)b (rn f v)w s0 m0 qm raw actual0 w0).
 pose proof (m _ mp) as p0;rewrite frame_rename in p0;cbn [rename_formula];eapply transitivity;[|exact identified].
 eapply (ArithmeticFusedHigherSweepSubstitution.agree J (rename_parameters f P)(ren f s)(ren f p)q (rn f(p 2))(rn f(p 1))(q 2)(q 1)(rn f n)(rn f t)(rn f x)(rn f y)(rn f a)b(rn f z)w);
 [exact m0|sent m ms frame_rename|exact p0|exact qm|exact (and_left _ _ _ p0)|exact (and_left _ _ _ qm)|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m st)|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sx)|sent m edge actual_rename|field s0|sent m original ArithmeticParallelPassViewSyntax.contracted_rename|exact raw|apply or_right;sent m digit actual_rename|apply or_right;exact actual0].
Defined.
Theorem agree G K p s n t x y a z v (mk:derives G (conditions K))(mp:derives G (frame p))(ms:derives G (frame s))(sx:sc G n x)
 (tb:derives G (nf K (Succ n)t))(nu:derives G (nf K n y))(edge:derives G (actual s n x y))(original:derives G (sub p t x a))(digit:derives G (actual p n a z))
 (worker:derives G (sf K ArithmeticHereditaryProgram.SubstituteForm [one;Zero;n;t;y;v])):derives G (Eq z v).
Proof.
 eapply (ArithmeticGuardedSweepSingleton.choose G K n t y);[exact mk|exact tb|exact nu|].
 intros J f move P I ss sy wk;pose (mm:=and_left _ _ _ ss);pose (id:=and_left _ _ _ (and_right _ _ _ ss)).
 pose proof (move _ mk) as km;rewrite conditions_rename in km.
 pose proof (move _ worker) as r0;unfold sf in r0;rewrite ArithmeticHereditaryFacts.fact_rename in r0;cbn [map rename_term] in r0.
 pose (sf0:=ArithmeticTypedDestinationCarriers.worker J (rename_parameters f K) P ArithmeticHereditaryProgram.SubstituteForm
 [one;Zero;rn f n;rn f t;rn f y;rn f v] km mm sy wk r0).
 pose proof (ArithmeticTypedSourceSubstitutionExposure.replace _ _ _ _ _ _ _ _ _ _ _ (original_model _ _ mm)(worker_model _ _ mm) id sf0) as w.
 change (derives J (wr P one (rn f n)(ext I (rn f y))(rn f t)(rn f v))) in w.
 pose proof (move _ nu) as nu0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nu0.
 eapply (scoped J (rename_parameters f K)(rn f n)(rn f y) _ km nu0);intros Q g m scope_y;cbn [rename_formula];rewrite !ArithmeticEquality.rename_term_comp.
 pose (h:=ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ move m).
 eapply (selected Q (rename_parameters g P)(ren (fun i=>g(f i))p)(ren (fun i=>g(f i))s)(rn (fun i=>g(f i))n)(rn g I)(rn (fun i=>g(f i))t)(rn (fun i=>g(f i))x)(rn (fun i=>g(f i))y)(rn (fun i=>g(f i))a)(rn (fun i=>g(f i))z)(rn (fun i=>g(f i))v)).
 - pose proof (m _ ss) as s0;rewrite ArithmeticFusedOuterPassSingleFrame.seed_ren,!ArithmeticEquality.rename_term_comp in s0;exact s0.
 - sent h mp frame_rename.
 - sent h ms frame_rename.
 - exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ h sx).
 - rewrite !ArithmeticEquality.rename_term_comp in scope_y;exact scope_y.
 - sent h edge actual_rename.
 - sent h original ArithmeticParallelPassViewSyntax.contracted_rename.
 - sent h digit actual_rename.
 - pose proof (m _ w) as w0;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename,ArithmeticBinaryConstructors.binary_rename,!ArithmeticEquality.rename_term_comp in w0;exact w0.
Qed.
End ArithmeticFusedHigherSweepWorker.
Print Assumptions ArithmeticFusedHigherSweepWorker.agree.
