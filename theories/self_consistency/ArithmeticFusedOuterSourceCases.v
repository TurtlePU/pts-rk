(** Once the root's cost and the ordinary-substitution comparison are paid,
    the literal source goals follow. Neither payment contains an endpoint. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup ArithmeticFusedOuterSourceAlign ArithmeticFusedOuterSourceSelect ArithmeticFusedOuterSourceTrace
 ArithmeticFusedOuterSourceRules ArithmeticFusedOuterRootSelect ArithmeticFusedOuterRootOutput ArithmeticFusedOuterRootNames
 ArithmeticTypedSourceTransfer ArithmeticSourceTypedEndpoint ArithmeticOuterCodomainVariable ArithmeticSelectedCodomainLeaves
 ArithmeticParallelPassObservation ArithmeticWorkerConstructionSetup ArithmeticFusedFutureFrameEntries ArithmeticFusedZeroFrameWitnesses
 ArithmeticTypedSingleSetup ArithmeticTypedSingleModelLimits ArithmeticIdentityReplaceSyntax ArithmeticFusedIdentityLimit ArithmeticSourceLocations
 ArithmeticSourceBetaLeafCases ArithmeticSourceApplicationObservations ArithmeticFusedOuterApplicationFamily ArithmeticMaximumFunctionality
 ArithmeticTypedSourceParallelContractum ArithmeticTypedSourceParallelEntries ArithmeticSourceApplicationSelection ArithmeticBinaryConstructors.
Module ArithmeticFusedOuterSourceCases.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries
 ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=(binary GExtend). Local Abbreviation one:=(Succ Zero).
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation single:=ArithmeticTypedSingleSetup.rename_parameters. Local Abbreviation ih:=ArithmeticTypedSingleSetup.identity.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame. Local Abbreviation sim:=ArithmeticFusedOuterSourceAlign.simulation.
Local Abbreviation target:=ArithmeticFusedOuterSourceAlign.target. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation trace:=ArithmeticFusedOuterSourceTrace.joint. Local Abbreviation root:=ArithmeticFusedOuterRootNames.physical_root.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (ArithmeticFusedFutureFrameEntries.worker s)).
Local Abbreviation choices:=ArithmeticFusedOuterSourceSelect.root_case. Local Abbreviation physical:=ArithmeticFusedOuterApplicationFamily.physical.
Local Abbreviation share:=ArithmeticTypedSourceParallelContractum.shared.
Record payments (both:bool) G s Q q n E t B U:=Paid {
 inclusion:derives G (inc (interpretation s) Q);
 body:if both then sim G (K s) q n E t U else unit;
 classifier:sim G (K s) q n E B U }.
Definition resource:=list formula->setup->parameters->(nat->term)->term->term->term->term->term->Type.
Definition tables_for (claim:resource) G H I P q n D A U e t B:=forall J f,mv G J f->forall W maps tables R N cuts V Z,
 let E:=ext (rn f I)(rn f U) in let s:=root (single f H)(rn f n)(rn f D)(rn f A) E (rn f e) W maps tables R N cuts V Z in
 ArithmeticFusedOuterRootSelect.priced s->derives J (ArithmeticFusedOuterRootOutput.selected s)->
 claim J s (rename_parameters f P)(ren f q)(rn f n) E (rn f t)(rn f B)(rn f U).
Definition origins_for (claim:resource) G H Q q n D A U e t B:=forall J f,mv G J f->forall I,
 derives J (Le I (ArithmeticFusedIdentityLimit.bound (rn f n)))->
 derives J (ArithmeticIdentityReplaceSyntax.identity (ih (single f H))(rn f n) I)->
 tables_for claim J (single f H) I (rename_parameters f Q)(ren f q)(rn f n)(rn f D)(rn f A)(rn f U)(rn f e)(rn f t)(rn f B).
Definition issue (claim:resource) G P Q q n D A U e t B:=forall J f R V IR IV IT IU IA tags,mv G J f->
 let H:=ArithmeticTypedSingleModelLimits.instance (rename_parameters f P) R V IR IV IT IU IA tags in
 derives J (ArithmeticTypedSingleSetup.conditions H)->
 origins_for claim J H (rename_parameters f Q)(ren f q)(rn f n)(rn f D)(rn f A)(rn f U)(rn f e)(rn f t)(rn f B).
Definition required both:=issue (payments both).
Definition price_only : resource:=fun G s Q _ _ _ _ _ _=>derives G (inc (interpretation s) Q).
Lemma target_ren both P n D u z c f:rename_formula f (target both P n D u z c)=target both (rename_parameters f P)(rn f n)(rn f D)(rn f u)(rn f z)(rn f c).
Proof. destruct both;[apply ArithmeticSourceTypedEndpoint.typed_ren|apply ArithmeticOuterCodomainVariable.sorted_ren]. Qed.
Definition integrate both G P Q q n D A U e t B u z c (obs:derives G (trace q n t B U u z))(pay:required both G P Q q n D A U e t B):
 choices both G P n D A U e t B c (target both Q n D u z c).
Proof.
 intros J f R V IR IV IT IU IA tags move H setup L g next I bound id0 M h step W maps tabs R1 N cuts V1 Z E s priced paid out.
 pose (cost:=pay J f R V IR IV IT IU IA tags move setup L g next I bound id0 M h step W maps tabs R1 N cuts V1 Z priced paid).
 pose proof (move _ obs) as o1;rewrite ArithmeticFusedOuterSourceTrace.joint_ren in o1.
 pose proof (next _ o1) as o2;rewrite ArithmeticFusedOuterSourceTrace.joint_ren in o2.
 pose proof (step _ o2) as o3;rewrite ArithmeticFusedOuterSourceTrace.joint_ren in o3.
 destruct cost as [cover agree_t agree_B];rewrite !target_ren.
 eapply ArithmeticFusedOuterSourceAlign.finish;[exact cover|exact o3|exact out|exact agree_t|exact agree_B].
Defined.
Definition beta (run:physical) G e a b c r d i k w p wa wc wt wx v q j h u z lo hi budget
 (obs:ArithmeticSourceBetaLeafCases.observations G e a b c r d i k w p wa wc wt wx v q j h u z)
 (mx:derives G (ArithmeticMaximumFunctionality.view (Succ lo) hi (p 12)))(low:derives G (Le (p 12) one))
 (pay:required true G (at_model w)(at_model b)(share v q)(p 2)(p 3)(wa 7)(wx 7)budget(wt 7)(wc 7)):
 derives G (ArithmeticSourceTypedEndpoint.typed (at_model b)(p 2)(p 3)u z (p 13)).
Proof. eapply ArithmeticFusedOuterSourceRules.beta;[exact run|exact obs|exact mx|exact low|intro tr;eapply integrate;[exact tr|exact pay]]. Defined.
Definition application (run:physical) G b e mid stop r d h C p w s mode v q j k u z lo hi budget
 (obs:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j k u z)
 (mx:derives G (ArithmeticMaximumFunctionality.view (Succ lo) hi (w 15)))(low:derives G (Le (w 15) one))
 (pay:required (ArithmeticFusedOuterSourceRules.both mode) G (at_model mid)(at_model stop)(share v q)(p 0)(p 1)(w 10)(w 2)
 budget(ArithmeticTypedSourceParallelEntries.subject mode w)(w 11)):
 derives G (ArithmeticSourceApplicationSelection.target mode (at_model stop) p w u z).
Proof.
 eapply ArithmeticFusedOuterSourceRules.application;[exact run|exact obs|exact mx|exact low|intro tr].
 destruct mode as [kind|].
 - exact (integrate false G (at_model mid)(at_model stop)(share v q)(p 0)(p 1)(w 10)(w 2)budget(w 11)(w 11)u z(w 16) tr pay).
 - exact (integrate true G (at_model mid)(at_model stop)(share v q)(p 0)(p 1)(w 10)(w 2)budget(w 1)(w 11)u z(w 16) tr pay).
Defined.
End ArithmeticFusedOuterSourceCases.
Print Assumptions ArithmeticFusedOuterSourceCases.beta.
Print Assumptions ArithmeticFusedOuterSourceCases.application.
