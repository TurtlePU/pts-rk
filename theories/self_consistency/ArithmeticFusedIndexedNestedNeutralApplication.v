(** Original rank-one application data pays all of the fixed conditions and
    the counted dependent readback needed by the residual-path theorem. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureGuardedFrame
 ArithmeticFusedFutureWindow ArithmeticFusedIndexedMemoryResult ArithmeticFusedFutureComputedEntry ArithmeticFusedGradedLeaves
 ArithmeticFusedCapturedMemory ArithmeticFusedResidualObservation ArithmeticFusedFramedFunding ArithmeticFusedPrepaidBudgetScale ArithmeticFusedOuterBinderPrices
 ArithmeticFusedReentryCarrier ArithmeticFusedCapturedNumerics ArithmeticFusedFutureObserverChoice ArithmeticFusedZeroSelection
 ArithmeticFusedIndexedApplicationInputs ArithmeticFusedIndexedApplicationRun ArithmeticFusedIndexedApplicationBudget ArithmeticFusedIndexedApplicationRead
 ArithmeticFusedIndexedNestedNeutralSupply ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticFusedZeroFrameWitnesses
 ArithmeticPairDeductions ArithmeticCallBounds ArithmeticTreeCodes ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.
Module ArithmeticFusedIndexedNestedNeutralApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module A:=ArithmeticFusedIndexedApplicationInputs.ArithmeticFusedIndexedApplicationInputs.
Module R:=ArithmeticFusedIndexedApplicationRun.ArithmeticFusedIndexedApplicationRun.

Module B:=ArithmeticFusedOuterBinderPrices.ArithmeticFusedOuterBinderPrices.
Module N:=ArithmeticFusedCapturedNumerics.ArithmeticFusedCapturedNumerics.
Module C:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Local Abbreviation rn:=rename_term. Local Abbreviation abs0:=ArithmeticFusedPrepaidBudgetScale.absolute. Local Abbreviation seed:=ArithmeticFusedFramedFunding.seed.
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation sort:=(unary TSort).
Local Abbreviation core s:= (ArithmeticTypingOffsetParameters.src_bound (target s)).
Local Abbreviation num s a i:=(fact (ArithmeticTypingOffsetParameters.src_original (target s)) (Succ (core s)) Natural [a;i]).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let o:=constr:(and_right _ _ _ h) in field o].
Definition terms O s v g fn (p:nat->term):=A.arguments (B.width0 s)(B.size s)(seed s)(abs0 O g)(depth v)(context v)
 fn (p 18)(p 15)(p 17)(p 19)(p 9)(p 10)(p 11)(p 12)(ArithmeticFusedIndexedNestedNeutralSupply.cost s).
Definition available G O s v w z a p g fn (ready:C.ready G s v w z) (req:derives G (ArithmeticFusedIndexedNestedNeutralSupply.data s v a p)):
 R.available G (terms O s v g fn p).
Proof.
 intros H f mv R0 T;cbn zeta;intros sm nm.
 pose proof (mv _ req) as h;rewrite ArithmeticFusedIndexedNestedNeutralSupply.data_ren in h.
 eapply (ArithmeticFusedIndexedNestedNeutralSupply.provide H (move_setup f s)(move_frame f v)(rn f w)(rn f z)(ArithmeticFusedIndexedNestedNeutralSupply.act f a)(ArithmeticFusedIndexedNestedNeutralSupply.act f p) (rn f (ArithmeticFusedIndexedNestedNeutralSupply.cost s)) R0 T
 (C.transport _ _ f s v w z mv ready) h);[rewrite ArithmeticFusedIndexedNestedNeutralSupply.cost_ren;apply reflexive|exact sm|exact nm].
Defined.
Section Physical.
Context (G:list formula) (O:parameters) (s:setup) (v:frame) (w z g fn:term) (p:nat->term) (a:nat->term)
 (ready:C.ready G s v w z)
 (replay:derives G (Le (ArithmeticFusedIndexedApplicationBudget.reserve (N.carrier s)) (core s)))
 (bg:derives G (Le g (N.carrier s))) (bo:derives G (Le (normal_bound O) (N.carrier s)))
 (na:derives G (num s (p 9)(p 10))) (ba:derives G (Le (sort (p 9)) (core s)))
 (nb:derives G (num s (p 11)(p 12))) (bb:derives G (Le (sort (p 11)) (core s))).
Let arg:=terms O s v g fn p. Let P:=B.world s v.
Definition fixed:derives G (A.fixed P arg).
Proof.
 pose (st:=B.fixed G s v w z ready O g (p 15)(p 17)(p 9)(p 10)(p 11)(p 12) bg bo na ba nb bb).
 assert (cost:derives G (Le (ArithmeticFusedIndexedNestedNeutralSupply.cost s) (ArithmeticFusedReentryCarrier.target (N.carrier s)))).
 { unfold ArithmeticFusedIndexedNestedNeutralSupply.cost,ArithmeticFusedReentryCarrier.target;ArithmeticFusedZeroSelection.pick. }
 assert (size:derives G (Le (ArithmeticFusedIndexedNestedNeutralSupply.cost s) (core s))) by (eapply transitive;[exact cost|apply ArithmeticFusedFutureObserverChoice.reentry_input]).
 unfold A.fixed;apply and_intro;[exact (and_left _ _ _ st)|].
 apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ st))|].
 apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ st)))|].
 apply and_intro;[exact na|apply and_intro;[exact ba|apply and_intro;[exact nb|apply and_intro;[exact bb|apply and_intro;[exact size|]]]]].
 eapply (ArithmeticFusedIndexedApplicationBudget.room G (target s) (N.carrier s) (ArithmeticFusedIndexedNestedNeutralSupply.cost s));[field st|exact cost|exact replay].
Defined.
Context (req:derives G (ArithmeticFusedIndexedNestedNeutralSupply.data s v a p)) (children:derives G (A.children P arg)).
Definition validity:derives G (A.result P arg).
Proof. eapply R.application;[exact fixed|exact children|exact (available G O s v w z a p g fn ready req)]. Defined.
Definition rigid x u:derives G (Not (ArithmeticTypedEnvironmentSyntax.lambda (app x u))).
Proof.
 apply imp_intro;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|apply here].
 unfold ArithmeticQuantifierBlocks.raise;cbn [rename_formula].
 eapply imp_elim;[apply (ArithmeticCallBounds.numeral_distinct (ArithmeticTreeCodes.tag_number TApp) (ArithmeticTreeCodes.tag_number TLam));discriminate|].
 eapply ArithmeticPairDeductions.first;apply here.
Defined.
Definition point (joined:derives G (ArithmeticFusedFutureComputedEntry.joined (local s v) (app (p 2) (p 3)) (p 6) (app fn (p 18)) (p 19))):
 derives G (ArithmeticFusedIndexedMemoryResult.point O (source s) (tick v) (local s v) (ArithmeticFusedFutureGuardedFrame.worlds s v)
 (seed s)(abs0 O g)(app (p 2)(p 3))(p 6)(app fn (p 18))(p 19)).
Proof.
 apply and_intro;[apply and_intro|].
 - apply and_intro;[exact joined|apply and_intro].
   + exact (ArithmeticFusedGradedLeaves.node_bound G s v _ _ _ _ (C.facts ready C.Started) joined).
   + eapply (B.to_physical G s v w z ready);exact validity.
 - apply ArithmeticFusedCapturedMemory.selective_rigid,rigid.
 - apply imp_intro,imp_intro,false_elim;eapply imp_elim;[do 2 apply under;apply rigid|apply here].
Defined.
End Physical.
End ArithmeticFusedIndexedNestedNeutralApplication.
Print Assumptions ArithmeticFusedIndexedNestedNeutralApplication.validity.
Print Assumptions ArithmeticFusedIndexedNestedNeutralApplication.point.
