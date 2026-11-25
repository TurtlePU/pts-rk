(** From the literal source beta, compute and price the hidden function
    classifier, including the observed codomain after crossing one binder. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNeutralSourceOrigin ArithmeticNeutralFundedProduct ArithmeticNeutralProjectionBudget
 ArithmeticNeutralProductHistory ArithmeticNeutralRawResult ArithmeticProjectedSweepWindow ArithmeticProjectedClassifierHistory ArithmeticProjectedNormalSweeps ArithmeticProjectedSweepTerms ArithmeticProjectedRawInput
 ArithmeticParallelPassBounds ArithmeticParallelPassModels ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticTypedSourceImages ArithmeticSourceBetaLeafCases ArithmeticSourceBetaCommonRoom
 ArithmeticSourceModelWitnesses ArithmeticSourceLocations ArithmeticTypedSourceTransfer ArithmeticSourcePremiseInduction ArithmeticTypedSourceSuperReplayHeight ArithmeticTypedSourceGreedyReplay ArithmeticNormalHistorySyntax
 ArithmeticTermTowerBounds ArithmeticScopeViews ArithmeticNormalizedProgram ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticAuxiliaryTypingConstructors ArithmeticCallBounds
 ArithmeticTypedSourceProductTyping ArithmeticNeutralTraceReadback ArithmeticProductResidualHistories ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticNeutralLiteralProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSourceLocations.ArithmeticSourceLocations ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rn:=rename_term.
Local Abbreviation ren:=ArithmeticParallelPassBounds.acted.
Local Abbreviation act:=ArithmeticSourcePremiseInduction.acted.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation it:=iterate.
Local Abbreviation src:=ArithmeticProjectedSweepWindow.source.
Local Abbreviation W0:=ArithmeticNeutralProductHistory.raw.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nrm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation win:=ArithmeticNeutralProjectionBudget.window.
Local Abbreviation br:=ArithmeticProductResidualHistories.branches.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Opaque iterate.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Definition width G mid v (x:derives G (Le (it 384 (digit mid)) v)):derives G (Le (W0 mid)(it 46 v)).
Proof. unfold W0,src;rewrite <-!iterate_add;change (derives G (Le (it (46+384)(digit mid))(it 46 v)));rewrite iterate_add;apply monotone;exact x. Qed.
Definition split G n y a b (H:sc G n y)(E:derives G (Eq y (pi a b))):sc G (Succ n) b.
Proof. destruct H as [V [R [m s]]];exists V,R;split;[exact m|].
 assert (f:derives G (fact R (Succ V) Scope [n;pi a b])) by (eapply ArithmeticFactTransport.transport;[|exact s];repeat first [split|apply eq_reflexivity|exact E|exact tt]).
 eapply and_right;exact (ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.PiNode V R n a b m f). Defined.
Definition root_price G v p:derives G (ArithmeticNeutralFundedProduct.prices (shr (it 48 v) p) v).
Proof.
 pose proof (ArithmeticTypedSourceSuperReplayHeight.graph G (it 48 v)) as g;rewrite <-iterate_add in g.
 pose proof (ArithmeticTypedSourceGreedyReplay.forms_price G (it 48 v)) as h;rewrite <-iterate_add in h.
 pose proof (ArithmeticTypedSourceSuperReplayHeight.syntax G (it 48 v)) as s;rewrite <-iterate_add in s.
 repeat apply and_intro;eapply transitive;[exact g| |exact s| |exact h|];apply height_monotone;lia. Defined.
Definition at_models G e a b c r d i k w p wa wc wt wx v q j h u z srcp f A B X (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)
 (P:derives G (ready (it 48 v) srcp))(T:derives G (ty (at_model w)(Succ(p 2))(xt(p 3)(wa 7)) f (pi A B)))
 (use:forall J g R q' lift d0 e0 A0 B0 H K prod,ext G J g->derives J (model (W0 (moved g w)) R (Succ(W0(moved g w))))->
 derives J (frm q')->derives J (win q' (rn g v) d0 e0 (rn g (p 12)))->sc J (Succ(rn g(p 2))) e0->
 derives J (Le prod (it 48 (rn g v)))->derives J (br (W0(moved g w)) R q' (rn g(p 2)) Zero (rn g(wx 7))(rn g A)(rn g B) prod (rn g(p 12)) lift d0 e0 A0 B0 H K)->derives J (rename_formula g X)):derives G X.
Proof.
 pose proof (ArithmeticProjectedSweepWindow.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as win0.
 pose proof (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as room;destruct room as [M MQ inc paidS paidN restS restN nn dd].
 pose proof (width _ _ _ (ArithmeticNeutralRawResult.start_height _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O)) as wid.
 destruct O as [[tr orig bg rr da dc dt dx] gr D fr whole c0];pose (P0:=at_model w).
 assert (nx:derives G (nrm P0 (p 2)(wx 7))) by (eapply ArithmeticTypedSourceImages.normal_value;eapply ArithmeticTypedSourceImages.subject;exact dx).
 assert (xx:derives G (Le (wx 7)(it 21 (src w)))).
 { eapply transitive;[exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Normal [p 2;wx 7] 1 nx)|eapply transitive;[exact (ArithmeticProjectedSweepWindow.source_bound _ _ _ _ _ win0)|apply increasing]]. }
 eapply (ArithmeticProjectedClassifierHistory.classifier G e w (p 12) v srcp P0 (p 2) Zero (wx 7)(xt (p 3)(wa 7)) f (pi A B));[exact win0|exact P|exact (ArithmeticTypedSourceTransfer.joint _ _ M)|exact (ArithmeticTypedSourceTransfer.joint _ _ M)|exact nx|exact T|apply zero|exact xx|].
 intros J g y prod tr0 mg value path;destruct value as [R original sub sy by0].
 pose proof (mg _ P) as pp;rewrite ArithmeticParallelPassBounds.ready_rename,iterate_rename in pp.
 pose (p1:=shr (it 48 (rn g v))(ren g srcp));pose proof (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ pp) as fr1.
 pose proof (mg _ wid) as ww;cbn [rename_formula] in ww;rewrite ArithmeticNeutralProductHistory.raw_ren,iterate_rename in ww.
 pose proof (and_right _ _ _ path) as cap;unfold ArithmeticProjectedSweepWindow.end_value in cap;rewrite ArithmeticTermTowerBounds.iterate_rename in cap.
 pose proof (transitive _ _ _ _ (ArithmeticDigitBounds.extend_left _ _ _) cap) as wprod.
 rewrite ArithmeticBinaryConstructors.binary_rename in sub;rewrite ArithmeticTermTowerBounds.iterate_rename,ArithmeticProjectedNormalSweeps.source_ren in original,sub.
 eapply (ArithmeticNeutralFundedProduct.observe J p1 (rn g v)(W0 (moved g w)) R (rn g (p 2)) Zero (rn g (wx 7))(rn g A)(rn g B) y prod (rn g (p 12)) tr0);[exact fr1|apply root_price|eapply transitive;[exact ww|apply height_monotone;lia]|exact original|exact sub|eapply and_left;exact path|].
 intros K l q' lift ar br0 aa bb H0 K0 ml fr2 shape pay fs;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (gl:=fun i=>l(g i));eapply (use K gl (rn l R) q' lift ar br0 aa bb H0 K0 (rn l prod) (join _ _ _ _ _ mg ml));[|exact fr2| | | |].
 - pose proof (ml _ original) as z0;rewrite model_rename in z0;cbn [rename_term] in z0.
   unfold W0,src;repeat first [rewrite iterate_rename in z0|rewrite ArithmeticProjectedNormalSweeps.source_ren in z0|rewrite ArithmeticEquality.rename_term_comp in z0];unfold src in z0;cbn [moved digit] in z0 |- *;rewrite ArithmeticEquality.rename_term_comp in z0;exact z0.
 - repeat rewrite ArithmeticEquality.rename_term_comp in pay;exact pay.
 - apply (split _ _ (rn l y) ar br0);[pose proof (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ ml sy) as sc0;rewrite ArithmeticEquality.rename_term_comp in sc0;exact sc0|exact shape].
 - pose proof (ml _ wprod) as z0;cbn [rename_formula] in z0;rewrite iterate_rename,ArithmeticEquality.rename_term_comp in z0;exact z0.
 - unfold gl,W0,src;repeat first [rewrite ArithmeticNeutralProductHistory.raw_ren in fs|rewrite ArithmeticEquality.rename_term_comp in fs];unfold W0,src in fs;cbn [moved digit] in fs |- *;rewrite ArithmeticEquality.rename_term_comp in fs;exact fs.
Qed.
End ArithmeticNeutralLiteralProduct.
Print Assumptions ArithmeticNeutralLiteralProduct.at_models.
