(** Construct a common observer for the literal raw substitution at the
    terminal operand and one greedy sweep of that exact raw result. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticScopeCarrier ArithmeticScopePolynomialRecovery ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticParallelPassData ArithmeticParallelPassBounds ArithmeticParallelPassModels ArithmeticParallelPassExistence ArithmeticParallelPassInduction
 ArithmeticTypedSourceParallelContractum ArithmeticWorkerBodyParallelProgram ArithmeticProjectedRawInput ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroSelection ArithmeticModelCarrier
 ArithmeticGuardedSubstitutionSweep ArithmeticDomainSyntax ArithmeticTermTowerBounds.
Module ArithmeticFusedHigherSweepFresh.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation sub:=ArithmeticParallelPassViewSyntax.contracted. Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw.
Local Abbreviation shared:=ArithmeticTypedSourceParallelContractum.shared. Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Definition raw_cover G W:derives G (Le W (ArithmeticParallelPassBounds.raw W)).
Proof.
 eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
 eapply transitive;[|apply ArithmeticScopeCarrier.carrier_bound,reflexive];apply ArithmeticCallBounds.forget_successor,ArithmeticParallelPassBounds.scope_input,reflexive.
Defined.
Definition step G W R n t y b Z (mr:derives G (model W R (Succ W)))(r:derives G (raw W R t y b))(sb:sc G n b)
 (use:forall J f p w,mv G J f->derives J (frame p)->derives J (sub p (rn f t)(rn f y)(rn f b))->derives J (actual p (rn f n)(rn f b) w)->derives J (rename_formula f Z)):derives G Z.
Proof.
 pose (L:=Add W (Add n b));eapply (ArithmeticParallelPassModels.all_tables G L);intros J f p m _ P;pose (B:=rn f L).
 pose (q:=shared B p);pose (qm:=ArithmeticTypedSourceParallelContractum.shared_model J B p P).
 pose proof (m _ mr) as mr0;rewrite model_rename in mr0;pose proof (m _ r) as r0;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in r0.
 assert (g:derives J (sub q (rn f t)(rn f y)(rn f b))).
 { eapply (ArithmeticModelCarrier.original_fact J (rn f W)(ArithmeticParallelPassBounds.raw B));[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply raw_cover]|exact mr0|exact (and_left _ _ _ qm)|exact r0]. }
 destruct (ArithmeticProjectedRawInput.scoped_up G n b J f m sb) as [X [T [mm ss]]].
 assert (small:derives J (Le (Add (rn f n)(rn f b))B)) by (unfold B,L;apply ArithmeticDigitBounds.extend_left).
 pose (accept:=ArithmeticParallelPassInduction.total J B p (rn f n)(rn f b)P small (ArithmeticParallelPassExistence.scoped J X T B p (rn f n)(rn f b)mm P small ss)).
 eapply (ArithmeticParallelPassData.open_result _ _ _ _ _ _ accept);intros K h w carry result;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (carry _ qm) as mf;rewrite frame_rename in mf;pose proof (carry _ g) as gw;rewrite ArithmeticParallelPassViewSyntax.contracted_rename,!ArithmeticEquality.rename_term_comp in gw.
 eapply (use K (fun i=>h(f i))(ren h q) w (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m carry) mf gw).
 change (derives K (ArithmeticWorkerBodyParallelProgram.pass (rn h (ArithmeticParallelPassBounds.runs B))(rn h (p 4))(rn (fun i=>h(f i))n)(rn (fun i=>h(f i)) b)w)).
 rewrite ArithmeticParallelPassBounds.runs_rename,<-(ArithmeticEquality.rename_term_comp n h f),<-(ArithmeticEquality.rename_term_comp b h f).
 exact (and_left _ _ _ (and_right _ _ _ result)).
Defined.
Theorem choose G n t y Z (st:sc G (Succ n)t)(sy:sc G n y)
 (use:forall J f p b w,mv G J f->derives J (frame p)->derives J (sub p (rn f t)(rn f y)b)->derives J (actual p (rn f n)b w)->derives J (rename_formula f Z)):derives G Z.
Proof.
 pose (B:=sum [n;t;y]);eapply (ArithmeticProjectedRawInput.observe G B n Zero y t _ sy st (zero G n));[unfold B;ArithmeticFusedZeroSelection.pick|unfold B;ArithmeticFusedZeroSelection.pick|unfold B;ArithmeticFusedZeroSelection.pick|].
 intros J f b m v;destruct v as [R M r sb price].
 eapply (step J _ R (rn f n)(rn f t)(rn f y)b _ M r sb);intros K g p w carry mq sw digit.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite (ArithmeticEquality.rename_term_comp t g f),(ArithmeticEquality.rename_term_comp y g f) in sw;rewrite (ArithmeticEquality.rename_term_comp n g f) in digit.
 exact (use K (fun i=>g(f i)) p (rn g b) w (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m carry) mq sw digit).
Qed.
End ArithmeticFusedHigherSweepFresh.
Print Assumptions ArithmeticFusedHigherSweepFresh.choose.
