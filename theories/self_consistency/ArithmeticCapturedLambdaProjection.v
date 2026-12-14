(** Follow the lambda from the contraction row to the final function.
    Its projected body and the operand and contractum all retain the same
    remaining number of steps. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticNormalHistorySyntax ArithmeticNormalHistoryNodeSyntax ArithmeticParallelPassBounds
 ArithmeticParallelPassObservation ArithmeticApplicationResidualCases ArithmeticLambdaWorkerProfile ArithmeticGreedyProductProjection ArithmeticGreedyProductExposure ArithmeticGreedyProjectionObserver
 ArithmeticNeutralProjectionBudget ArithmeticNeutralTraceReadback ArithmeticNeutralFundedProduct ArithmeticNeutralLiteralProduct ArithmeticGreedyBoundedEndpoint ArithmeticGreedyLocalPrice
 ArithmeticTypedSourceParallelContractum ArithmeticSourceModelWitnesses ArithmeticGreedyReturningApplication ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticProjectedRawInput ArithmeticParallelPassViewSyntax
 ArithmeticTypedSourceSuperReplayHeight ArithmeticTypedSourceGreedyReplay ArithmeticTermTowerBounds ArithmeticProjectedSweepWindow.
Module ArithmeticCapturedLambdaProjection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation it:=iterate.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation view:=ArithmeticGreedyProductProjection.Binder.fields.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation win:=ArithmeticNeutralProjectionBudget.window.
Local Abbreviation small:=ArithmeticNeutralTraceReadback.fields.
Local Abbreviation prices:=ArithmeticNeutralFundedProduct.prices.
Local Abbreviation graph:=ArithmeticGreedyProjectionObserver.graph.
Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Opaque iterate.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac grow h:=eapply transitive;[exact h|apply height_monotone;lia].
Definition start_bound G p n t u r (H:derives G (pre (p 0)(p 5) n t u r)):derives G (Le t (Exp(Succ(p 0)))).
Proof. eapply ex_elim;[exact H|];eapply ArithmeticNormalHistoryNodeSyntax.digit_range,ArithmeticNormalHistorySyntax.last,and_right,here. Defined.
Definition shared_price G v p:derives G (prices (shr v p) v).
Proof. repeat apply and_intro;first [grow (ArithmeticTypedSourceSuperReplayHeight.graph G v)|grow (ArithmeticTypedSourceSuperReplayHeight.syntax G v)|grow (ArithmeticTypedSourceGreedyReplay.forms_price G v)]. Defined.
Definition lambda_at G v p n t u r T A b X (M:derives G (frame p))(C:derives G (prices p v))(AA:derives G (Le A (it 350 v)))(BB:derives G (Le b (it 350 v)))
 (E:derives G (Eq t (lam A b)))(H:derives G (hist (p 0)(p 5) n t u r T))
 (use:forall J f q a' b' K L,ext G J f->derives J (frame q)->derives J (win q (rn f v)(rn f A)(rn f b)(rn f r))->
 derives J (view TLam (q 0)(q 5)(rn f n)(rn f A)(rn f b)(rn f u)(rn f r) a' b' K L)->derives J (rename_formula f X)):derives G X.
Proof.
 assert (src:derives G (hist (p 0)(p 5) n (lam A b) u r T)).
 { apply and_intro;[eapply and_left;exact H|apply and_intro;[eapply and_left;eapply and_right;exact H|apply and_intro;[eapply ArithmeticNormalHistorySyntax.initial;exact H|apply and_intro;[|eapply ArithmeticNormalHistorySyntax.trace_rows;exact H]]]].
   eapply ArithmeticLambdaWorkerProfile.digit_value;[exact E|eapply ArithmeticNormalHistorySyntax.last;exact H]. }
 pose proof (ArithmeticNormalHistorySyntax.length_bound _ _ _ _ _ _ _ _ H) as rr.
 assert (m0:derives G (small p r v)).
 { repeat apply and_intro;first [grow (and_left _ _ _ C)|grow (and_left _ _ _ (and_right _ _ _ C))|grow (and_right _ _ _ (and_right _ _ _ C))|eapply transitive;[exact rr|grow (and_left _ _ _ C)]]. }
 eapply (ArithmeticGreedyProjectionObserver.fresh G p (Add A b));intros J f Z m MZ;pose proof (m _ M) as mm;rewrite ArithmeticParallelPassObservation.frame_rename in mm;pose (q0:=graph (ren f p)(Add (rn f A)(rn f b)) Z).
 pose proof (ArithmeticGreedyProjectionObserver.new_frame _ _ _ _ mm MZ) as qq.
 assert (budget:derives J (win q0 (rn f v)(rn f A)(rn f b)(rn f r))).
 { pose proof (m _ C) as c;rewrite ArithmeticNeutralFundedProduct.prices_ren in c;eapply ArithmeticNeutralProjectionBudget.generic;[pose proof (m _ m0) as z;unfold small in z;cbn [rename_formula] in z;rewrite iterate_rename in z;exact z|get c|get c| |];first [solve [pose proof (m _ AA) as z;cbn [rename_formula] in z;rewrite iterate_rename in z;exact z]|solve [pose proof (m _ BB) as z;cbn [rename_formula] in z;rewrite iterate_rename in z;exact z]]. }
 pose proof (m _ src) as ss;rewrite ArithmeticNormalHistorySyntax.history_rename,ArithmeticBinaryConstructors.binary_rename in ss.
 eapply (ArithmeticGreedyProductProjection.Binder.open_projected TLam);[exact (ArithmeticGreedyProductExposure.Binder.local true J (ren f p) _ _ _ _ _ _ Z mm MZ ss)|].
 intros K g a' b' L K0 mv proj;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (fg:=fun i=>g(f i));eapply (use K fg (ren g q0) a' b' L K0 (join _ _ _ _ _ m mv)).
 - pose proof (mv _ qq) as z;rewrite ArithmeticParallelPassObservation.frame_rename in z;exact z.
 - pose proof (mv _ budget) as z;rewrite ArithmeticNeutralProjectionBudget.window_ren in z;repeat rewrite ArithmeticEquality.rename_term_comp in z;exact z.
 - repeat rewrite ArithmeticEquality.rename_term_comp in proj;exact proj.
Qed.
Theorem projected G v p n f F k A b X (M:derives G (frame (shr v p)))(E:derives G (Eq f (lam A b)))(H:derives G (pre ((shr v p) 0)((shr v p) 5) n f F k))
 (use:forall J g q a' b' L K,ext G J g->derives J (frame q)->derives J (win q (rn g v)(rn g A)(rn g b)(rn g k))->
 derives J (view TLam (q 0)(q 5)(rn g n)(rn g A)(rn g b)(rn g F)(rn g k) a' b' L K)->derives J (rename_formula g X)):derives G X.
Proof.
 pose (p0:=shr v p);pose proof (ArithmeticGreedyLocalPrice.endpoint G v f (start_bound _ p0 _ _ _ _ H)) as lim.
 assert (ff:derives G (Le (lam A b)(it 350 v))) by (eapply transitive;[eapply left_equality;[exact E|exact lim]|apply height_monotone;lia]).
 eapply ex_elim;[exact H|];unfold shift_formula;match goal with |-derives (?U::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G U);pose proof (and_right _ _ _ (here K U)) as path end.
 pose proof (m _ M) as mm;rewrite ArithmeticParallelPassObservation.frame_rename in mm;pose proof (m _ (shared_price G v p)) as pc;rewrite ArithmeticNeutralFundedProduct.prices_ren in pc.
 pose proof (m _ E) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq;pose proof (m _ ff) as fl;cbn [rename_formula] in fl;rewrite iterate_rename,ArithmeticBinaryConstructors.binary_rename in fl.
 eapply (lambda_at _ (rn S v)(ren S p0)(rn S n)(rn S f)(rn S F)(rn S k)(Var 0)(rn S A)(rn S b));[exact mm|exact pc|eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact fl]|eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact fl]|exact eq|exact path|].
 intros J g q a' b' L K mv fm win0 proj;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use J (fun i=>g(S i)) q a' b' L K (join _ _ _ _ _ m mv) fm);[repeat rewrite ArithmeticEquality.rename_term_comp in win0;exact win0|repeat rewrite ArithmeticEquality.rename_term_comp in proj;exact proj].
Qed.
End ArithmeticCapturedLambdaProjection.
Print Assumptions ArithmeticCapturedLambdaProjection.projected.
