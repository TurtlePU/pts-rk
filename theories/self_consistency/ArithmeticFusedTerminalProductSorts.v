(** On a physical source frame, the selected observer pays for a sort-zero
    declaration, its extended scope and self-readback. This declaration can
    be lifted at an arbitrary terminal insertion, without a graded lookup
    or a second physical frame at the destination. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder
 ArithmeticTermTowerBounds ArithmeticJointWorkerHelpers ArithmeticTreeCodes ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNumericConstructors ArithmeticScopeConstructors
 ArithmeticContextConstructors ArithmeticReadbackConstructors ArithmeticNormalConstructors ArithmeticNormalCallBounds
 ArithmeticStructuralCallBounds ArithmeticModelCarrier ArithmeticTypedSourceProductGrade ArithmeticTypingOffsetParameters
 ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedFutureWindow ArithmeticFusedFutureGuardedLeaves ArithmeticFusedFutureInsertions ArithmeticFusedFutureInsertionLeaves ArithmeticFusedFutureInsertionProducts
 ArithmeticFusedFutureModalWorld ArithmeticFusedFutureModalProducts ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureFrameAnchor
 ArithmeticFusedFutureObserverChoice ArithmeticFusedPhysicalPrices ArithmeticFusedCapturedReturnFrame ArithmeticFusedCapturedRestartContext
 ArithmeticFusedCapturedNumerics ArithmeticFusedReentryCarrier ArithmeticFusedFuturePhysicalChild ArithmeticFusedZeroSelection
 ArithmeticFusedAtomicAppendBudget ArithmeticFusedFutureLiftedReplay ArithmeticFusedRankOneReplaySyntax ArithmeticFusedZeroBinderPrice.
Module ArithmeticFusedTerminalProductSorts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module M:=ArithmeticFusedFutureModalWorld.ArithmeticFusedFutureModalWorld.
Module T:=ArithmeticFusedFutureModalProducts.ArithmeticFusedFutureModalProducts.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation low:=Q.src_bound.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation data s:=(ArithmeticFusedFutureBinderChoice.data (worker s) (original_ctx s) (original_target s) (duration s)).
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation s0:=(unary TSort (nc 0)).
Local Abbreviation s1:=(unary TSort (nc 1)).
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation qn:=ArithmeticNormalizedProgram.query.
Local Abbreviation nrm:=ArithmeticNormalizedProgram.Normal.
Local Abbreviation atm:=ArithmeticNormalizedProgram.AtomicNormal.
Local Abbreviation ra:=ArithmeticNormalizedProgram.ReadA.
Local Abbreviation rn:=ArithmeticNormalizedProgram.ReadN.
Local Abbreviation srcfact p op xs:=(ArithmeticCheckerFacts.fact (Q.src_original p) (Succ (low p)) op xs).
Local Abbreviation ctx p n D:=(ArithmeticCheckerFacts.fact (Q.scope_table p) (Succ (Q.scope_bound p)) Context [n;D]).
Local Abbreviation norm p n:=(ArithmeticNormalizedFacts.fact (Q.src_aux p) (Succ (low p)) nrm [n;s0]).
Definition read0:=unary CVar (atom TSort).
Local Abbreviation read p n:=(ArithmeticNormalizedFacts.fact (Q.src_aux p) (Succ (low p)) rn [n;s0;read0;s0]).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let v:=constr:(and_right _ _ _ h) in field v].
Definition heads n D:=ArithmeticFusedZeroSelection.sum
 [invoke Positive [nc 1;one];invoke Natural [nc 1;one];invoke Natural [nc 0;Zero];invoke Maximum [one;Zero;one];
  invoke Scope [n;s0];qn atm [n;s0];qn nrm [n;s0];qn ra [n;s0;atom TSort;s0];qn rn [n;s0;read0;s0];
  invoke Context [Succ n;xt D s0];s0].
Lemma heads_sub n D f:subst_term f (heads n D)=heads (subst_term f n) (subst_term f D).
Proof. unfold heads,ArithmeticFusedZeroSelection.sum,qn;cbn [fold_right subst_term];rewrite !ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma fits:ArithmeticTermTowerBounds.height (heads (Var 0) (Var 1))<=ArithmeticJointWorkerHelpers.height.
Proof.
 eapply Nat.le_trans;[|exact ArithmeticFusedCapturedRestartContext.fits].
 change (ArithmeticTermTowerBounds.height (heads (Var 0) (Var 1))<=115);vm_compute;lia.
Qed.
Section Physical.
Context (G:list formula) (s:setup) (v:frame) (w Z:term) (ready:R.ready G s v w Z).
Let st:=R.facts ready R.Started.
Let model0:=ArithmeticFusedFutureWindow.prefix G s v st.
Let rr:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s) (ArithmeticWorkerConstructionSetup.source (worker s))
  (bound s) (arity v) (domain v) (depth v) (env v)):=ltac:(field st).
Definition depth_bound:derives G (Le (depth v) (bound s)).
Proof. eapply left_equality;[apply arithmetic,addition_zero|exact (ArithmeticFusedPhysicalPrices.physical_depth G s v w Z ready Zero (zero _ _))]. Defined.
Definition depth_data:derives G (Le (depth v) (data s)).
Proof. eapply transitive;[exact depth_bound|]. eapply transitive;[apply ArithmeticFusedAtomicAppendBudget.original|].
 eapply transitive;[exact (ArithmeticFusedCapturedNumerics.allowance_worker G s ltac:(field rr))|].
 eapply transitive with (t:=ArithmeticHereditaryNormalSetup.worker_bound (physical s));[field (and_left _ _ _ rr)|].
 eapply ArithmeticFusedFutureFrameAnchor.worker_bound;field st.
Defined.
Definition paid (active:derives G (Le one (duration s))):derives G (Le (heads (depth v) (context v)) (low (target s))).
Proof.
 pose (U:=data s). pose (I:=ArithmeticFusedFutureObserverChoice.input (origin s) (worker s) (width s) (bound s) (price s)).
 pose (r:=ArithmeticFusedReentryCarrier.numerics (origin s) (worker s) (duration s) U I).
 pose (tower:=ArithmeticTermTowerBounds.iterate ArithmeticJointWorkerHelpers.height U).
 assert (h:derives G (Le (heads (depth v) (context v)) tower)).
 { eapply transitive;[eapply ArithmeticFusedZeroBinderPrice.two;[exact heads_sub|reflexivity|exact depth_data|
   exact (ArithmeticFusedCapturedReturnFrame.physical G s v st)]|apply ArithmeticTermTowerBounds.height_monotone;exact fits]. }
 assert (step:derives G (Le tower (Mul tower (duration s)))) by
 (eapply left_equality;[apply ArithmeticMultiplicationLaws.one_right|apply ArithmeticMultiplicationOrder.right_monotone;exact active]).
 assert (reserve:derives G (Le tower r)) by
 (unfold r,ArithmeticFusedReentryCarrier.numerics;eapply transitive;[exact step|];
  eapply transitive;[apply ArithmeticDigitBounds.extend_left|];ArithmeticFusedZeroSelection.pick).
 eapply transitive;[exact h|eapply transitive;[exact reserve|]].
 eapply transitive;[|apply ArithmeticFusedFutureObserverChoice.reentry_input].
 eapply transitive;[exact (ArithmeticCallBounds.field 0 [r;r] G)|].
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|].
 unfold ArithmeticFusedReentryCarrier.target,ArithmeticNormalizedProgram.query,invoke;ArithmeticFusedZeroSelection.pick.
Defined.
Definition sort_price:derives G (Le s0 (W.price (worlds s v))).
Proof.
 pose (vis:=ArithmeticFusedFutureObserverChoice.vis (classifier s)).
 eapply transitive with (t:=qn nrm [vis;vis]).
 - apply ArithmeticStructuralCallBounds.pair_monotone;[do 4 apply ArithmeticSuccessorDeductions.successor_monotone;apply zero|apply zero].
 - eapply transitive with (t:=w).
   + eapply transitive with (t:=ArithmeticNormalCallBounds.both_head vis vis);[apply ArithmeticAdditionCancellation.extend_right|].
     eapply transitive;[|exact (R.facts ready R.SourceFloor)];unfold ArithmeticFusedFuturePhysicalChild.source_floor;ArithmeticFusedZeroSelection.pick.
   + eapply transitive;[exact (ArithmeticFusedPhysicalPrices.width_cover G s v w Z ready)|].
     eapply transitive;[exact (ArithmeticFusedPhysicalPrices.bound_cover G s v w Z ready)|apply ArithmeticAdditionCancellation.extend_right].
Defined.
Context (active:derives G (Le one (duration s))).
Let b0:=paid active.
Local Ltac pay:=eapply transitive;[|exact b0];unfold heads;ArithmeticFusedZeroSelection.pick.
Let q:=target s. Let n:=depth v. Let D:=context v.
Let orig:=ArithmeticTypingOffsetSetup.source_original _ _ model0.
Let aux:=ArithmeticTypingOffsetSetup.source_auxiliary _ _ model0.
Definition zero_grade:derives G (srcfact q Natural [nc 0;Zero]).
Proof. eapply ArithmeticNumericConstructors.zero;[exact orig|pay]. Defined.
Definition one_grade:derives G (srcfact q Natural [nc 1;one]).
Proof. eapply ArithmeticNumericConstructors.from_positive;[exact orig|eapply ArithmeticNumericConstructors.one;[exact orig|pay]|pay]. Defined.
Definition maximum:derives G (srcfact q Maximum [one;Zero;one]).
Proof. exact (ArithmeticTypedSourceProductGrade.maximum G false (low q) (Q.src_original q) one Zero orig (zero _ _) ltac:(pay)). Defined.
Definition sort_scope:derives G (srcfact q Scope [n;s0]).
Proof. eapply (ArithmeticScopeConstructors.leaf _ false _ _ _ _ Zero);[exact orig|exact zero_grade|apply eq_reflexivity|pay]. Defined.
Definition normal:derives G (norm q n).
Proof. eapply ArithmeticNormalConstructors.atomic;[exact aux|eapply (ArithmeticNormalConstructors.leaf G false);[exact aux|exact sort_scope|pay]|pay]. Defined.
Definition quoted:derives G (read q n).
Proof. eapply ArithmeticReadbackConstructors.atomic;[exact aux|eapply (ArithmeticReadbackConstructors.leaf G false);[exact aux|exact sort_scope|pay]|pay]. Defined.
Definition extended:derives G (ctx q (Succ n) (xt D s0)).
Proof. eapply ArithmeticContextConstructors.extension;[exact (ArithmeticTypingOffsetModels.scope_original _ q model0)|
 exact (ArithmeticFusedFutureGuardedLeaves.context_scope _ _ _ st)|exact (ArithmeticTypingOffsetModels.old_scope_fact _ q _ _ model0 sort_scope)|].
 eapply transitive;[|exact (ArithmeticTypingOffsetModels.source_scope_bound _ q model0)];pay.
Defined.
Definition ordinary:derives G (ArithmeticFusedFutureInsertionProducts.domain q n D s0 (nc 0) Zero read0).
Proof.
 pose proof (ArithmeticFusedFutureGuardedLeaves.context_scope _ _ _ st) as sc.
 unfold ArithmeticFusedFutureInsertionProducts.domain;do 6 (apply and_intro;[first[exact sc|exact extended|exact normal|exact quoted|exact zero_grade|pay]|]).
 eapply ArithmeticFusedFutureInsertionLeaves.universe;[exact model0|exact sc|exact zero_grade].
Defined.
Definition domain:derives G (T.domain (M.Retained (worlds s v)) n D s0 (nc 0) Zero read0).
Proof.
 pose proof ordinary as h. unfold T.domain.
 apply and_intro;[apply and_intro;[eapply transitive;[exact depth_bound|apply ArithmeticAdditionCancellation.extend_right]|exact sort_price]|].
 do 6 (apply and_intro;[field h|]).
 eapply ArithmeticFusedFutureGuardedLeaves.restrict;field h.
Defined.
Definition product:derives G (ArithmeticFusedFutureInsertions.all q n D (binary TPi s0 s0) s1).
Proof.
 eapply (ArithmeticFusedFutureInsertionProducts.product G q n D s0 s0 (nc 0) Zero (nc 0) Zero (nc 1) one read0);[exact model0|].
 apply and_intro;[exact ordinary|apply and_intro;[|apply and_intro;[exact one_grade|exact maximum]]].
 apply and_intro;[exact zero_grade|apply and_intro;[pay|]].
 eapply ArithmeticFusedFutureInsertionLeaves.universe;[exact model0|exact extended|exact zero_grade].
Defined.
End Physical.
End ArithmeticFusedTerminalProductSorts.
Print Assumptions ArithmeticFusedTerminalProductSorts.domain.
Print Assumptions ArithmeticFusedTerminalProductSorts.product.
