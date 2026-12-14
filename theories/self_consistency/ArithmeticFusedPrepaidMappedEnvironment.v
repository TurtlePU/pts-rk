(** The selected compact unit image interprets the original context at the
    intermediate destination. The high Wf and low context scope are read from
    the insertion and lookup state at that destination. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticFactTransport ArithmeticJointEnvironment
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetReamount ArithmeticWorkerConstructionSetup
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureGuardedBinder
 ArithmeticFusedGradedCaptureBody ArithmeticFusedAtomicAppendBudget ArithmeticFusedComputedArgument
 ArithmeticFusedCapturedCompactImage ArithmeticFusedCapturedReindexPhysical ArithmeticFusedCapturedReindexEnvelope
 ArithmeticFusedCapturedSupportedEntries ArithmeticFusedPrepaidRowsLookup ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedPrepaidMappedEnvironment.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module H:=ArithmeticFusedCapturedSupportedEntries.ArithmeticFusedCapturedSupportedEntries.
Module E:=ArithmeticFusedCapturedReindexEnvelope.ArithmeticFusedCapturedReindexEnvelope.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Local Abbreviation n p:=(depth (H.stage p)).
Local Abbreviation X p:=(H.destination p).
Local Abbreviation b p:=(ArithmeticFusedAtomicAppendBudget.budget (bound (H.owner p))).
Local Abbreviation K p:=(ArithmeticWorkerConstructionSetup.source (worker (H.owner p))).
Local Abbreviation one:=(Succ Zero).
Local Abbreviation up1:=(fun i:nat=>1+i).
Definition interpreted p F:=ArithmeticJointEnvironment.environment (H.observer p) (K p) (interpretation (H.owner p))
 (b p) Zero (H.count p) (H.original p) (Succ (n p)) (X p) F.
Definition joint G p w Z (ready:R.ready G (H.owner p) (H.stage p) w Z)
 (world:derives G (H.law p H.World)) (lookup:derives G (H.law p H.Lookup)) IT F
 (table:derives G (E.table0 p IT)) (restored:derives G (E.restored p IT F)):derives G (interpreted p F).
Proof.
 pose (s:=H.owner p);pose (v:=H.stage p).
 pose proof (ArithmeticFusedGradedCaptureBody.initial G s v w Z ready) as initial.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ initial))) as prev.
 pose (Q:=ArithmeticTypingOffsetReamount.at_amount (target s) (H.residual p) IT).
 pose proof (ArithmeticFusedCapturedCompactImage.plus_one G (n p)) as en.
 pose (same:=(en,(eq_reflexivity G (X p),tt))).
 eapply (ArithmeticFusedPrepaidRowsLookup.joint _ _ _ Q);[|exact restored].
 eapply ArithmeticFusedComputedArgument.context_frame.
 - apply and_intro;[exact table|exact (and_right _ _ _ prev)].
 - exact (ArithmeticFusedComputedArgument.append_source _ (local s v) initial (ArithmeticFusedFutureGuardedBinder.worker_room _ s)).
 - eapply (ArithmeticFactTransport.transport G _ _ _ [Add (n p) one;X p] [Succ (n p);X p] same).
   exact (and_left _ _ _ (and_right _ _ _ lookup)).
 - eapply (ArithmeticFactTransport.transport G _ _ _ [Add (n p) one;X p] [Succ (n p);X p] same).
   exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ world))))).
Defined.
Local Abbreviation limit p:=(ArithmeticFusedCapturedReindexPhysical.limit (worker (H.owner p)) (H.previous p)).
Definition selected p I:=exists_block 1 (limit p)
 (And (And (E.same (H.ren up1 p) (Var 0)) (E.restored (H.ren up1 p) (up 1 I) (Var 0))) (interpreted (H.ren up1 p) (Var 0))).
Definition result p:=exists_block 1 (E.cap p) (And (E.table0 (H.ren up1 p) (Var 0)) (selected (H.ren up1 p) (Var 0))).
Definition at_table G p w Z t A u V (r:E.request G p w Z t A u V) I (table:derives G (E.table0 p I))
 (chosen:derives G (E.selected p I)):derives G (selected p I).
Proof.
 unfold selected;eapply (ArithmeticBoundedBlockMapping.map_block 1 (limit p));[|exact chosen].
 apply and_intro;[apply here|].
 match goal with |-derives ?H _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 1 (limit p) G _ : ArithmeticFusedZeroFrameWitnesses.move G H up1) end.
 pose proof (E.transport _ _ _ _ _ _ _ _ _ _ mv r) as rr.
 pose proof (mv _ table) as installed;rewrite E.table0_ren in installed.
 eapply joint;[exact (E.ready0 rr)|exact (E.requested rr)|exact (E.target_lookup rr)|exact installed|eapply and_right;apply here].
Defined.
Definition total G p w Z t A u V (r:E.request G p w Z t A u V):derives G (result p).
Proof.
 unfold result;eapply (ArithmeticBoundedBlockMapping.map_block 1 (E.cap p));[|exact (E.total _ _ _ _ _ _ _ _ r)].
 apply and_intro;[eapply and_left;apply here|].
 match goal with |-derives ?H _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 1 (E.cap p) G _ : ArithmeticFusedZeroFrameWitnesses.move G H up1) end.
 eapply at_table;[exact (E.transport _ _ _ _ _ _ _ _ _ _ mv r)|eapply and_left;apply here|eapply and_right;apply here].
Defined.
End ArithmeticFusedPrepaidMappedEnvironment.
Print Assumptions ArithmeticFusedPrepaidMappedEnvironment.joint.
Print Assumptions ArithmeticFusedPrepaidMappedEnvironment.total.
