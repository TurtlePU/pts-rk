(** Reassemble the full captured closure environment on the same compact
    image at a paid, arbitrary-cutoff unit insertion. The destination table
    is shared by all declarations. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticFiniteSetActions ArithmeticFusedCapturedSlotSupport ArithmeticFusedZeroFrameWitnesses ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount
 ArithmeticTypingOffsetTransport ArithmeticOffsetIdentityBudget ArithmeticEnvironmentMapSetup ArithmeticHereditaryNaturalitySetup ArithmeticWorkerConstructionSetup
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureGuardedPrefixes ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureWindow ArithmeticFusedFutureInsertionBinder ArithmeticFusedPhysicalPrices ArithmeticFusedGradedLookup
 ArithmeticFusedCapturedSlotOriginReturn ArithmeticFusedCapturedMemory ArithmeticFusedCapturedPrefix ArithmeticFusedCapturedNumerics ArithmeticFusedCapturedSlots
 ArithmeticFusedCapturedReturnBudget ArithmeticFusedCapturedCompactImage ArithmeticFusedCapturedReturnNormal
 ArithmeticFusedRankOneReplaySyntax ArithmeticFusedClosureBudget ArithmeticFusedClosureEnvironment ArithmeticFusedLookupScopes ArithmeticFusedAtomicAppendBudget
 ArithmeticFusedGradedCaptureBody ArithmeticFusedSpineImages ArithmeticFusedZeroSelectionActions ArithmeticFusedZeroSelection ArithmeticFusedCapturedReindexPhysical
 ArithmeticFusedCapturedReindexImages ArithmeticFusedCapturedReindexClassifiers ArithmeticFusedCapturedSupportedEntries.
Module ArithmeticFusedCapturedReindexEnvelope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module P:=ArithmeticFusedCapturedSupportedEntries.ArithmeticFusedCapturedSupportedEntries.
Module C:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module T:=ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module M:=ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module Y:=ArithmeticFusedCapturedCompactImage.ArithmeticFusedCapturedCompactImage.
Local Abbreviation prev:=ArithmeticFusedCapturedPrefix.target.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation K s:=(C.source (worker s)).
Local Abbreviation one:=(Succ Zero).
Local Abbreviation b:=ArithmeticFusedAtomicAppendBudget.budget.
Local Abbreviation dest P0 s v e I:= (ArithmeticTypingOffsetReamount.at_amount P0 e I).
Local Abbreviation env:=ArithmeticFusedClosureEnvironment.enveloped.
Local Abbreviation mem:=ArithmeticFusedCapturedMemory.origin_point.
Local Abbreviation slots:=ArithmeticFusedCapturedSlots.slots.
Local Abbreviation grade:=ArithmeticFusedGradedLookup.state.
Local Abbreviation rn:=rename_term.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].

Section Unit.
Context (G:list formula) (O:parameters) (S0:Q.parameters) (s:setup) (v:frame) (w Z:term) (physical:R.ready G s v w Z)
 (q k ctx E t A u V c I X seed g e IT F:term).
Let n:=depth v. Let m:=bound s. Let D:=context v. Let W0:=worker s. Let J:=interpretation s.
Let p:=P.Capture O S0 s v q k ctx E F I c X seed g e IT.
Context (mo:derives G (conditions O)) (small:derives G (Le (ArithmeticFusedZeroSelection.old O) (width s)))
 (reserve:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (origin0:derives G (mem O (K s) S0 (prev s v) m (tick v) n D u V q k ctx E t A))
 (slot0:derives G (slots (K s) J (worlds s v) seed g n D E))
 (edge:derives G (W.world (worlds s v) one I n D c X)) (look:derives G (grade (target s) seed g (Add n one) X))
 (paid:derives G (Le (Add one e) (remaining v)))
 (table:derives G (ArithmeticTypingOffsetSetup.conditions (dest (target s) s v e IT)))
 (image:derives G (Y.point W0 m q c n k E F)).
Let st:=R.facts physical R.Started.
Let fund:=R.facts physical R.Funding.
Let hw:derives G (C.conditions W0):=and_left _ _ _ (and_right _ _ _ fund).
Let tr:=C.transport_conditions _ _ hw.
Let fx:=and_left _ _ _ (and_left _ _ _ (ArithmeticFusedGradedCaptureBody.initial G s v w Z physical)).
Let room:derives G (ArithmeticFusedRankOneReplaySyntax.room J (K s) m):=ltac:(field fx).
Let en:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ origin0)).
Let old_state:=and_left _ _ _ en.
Let old_env:=and_left _ _ _ (and_right _ _ _ old_state).
Let storedF:=and_left _ _ _ (and_right _ _ _ image).
Let mp:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ image)).
Let ty:derives G (ArithmeticTypedEnvironmentSyntax.typing O k ctx t A):=ltac:(field origin0).
Let q1:derives G (Le (Succ q) m):=ltac:(eapply left_equality;[apply Y.plus_one|];
 exact (and_right _ _ _ (ArithmeticFusedCapturedReturnBudget.paid G s v O q k ctx t A n D one I c X
  (R.clock_eq physical) (R.bound_eq physical) st small ltac:(field origin0) ty edge))).
Let wd:=ArithmeticFusedPhysicalPrices.bound_cover G s v w Z physical.
Let wide:=ArithmeticFusedAtomicAppendBudget.original G m.
Let dn:derives G (Le (Succ n) (b m)):=ltac:(eapply transitive;[|exact wide];eapply left_equality;[apply Y.plus_one|];
 exact (ArithmeticFusedPhysicalPrices.physical_depth G s v w Z physical one ltac:(field (and_left _ _ _ edge)))).
Let kk:derives G (Le k (b m)):=ltac:(eapply transitive;[|exact wide];eapply transitive;[apply ArithmeticDiscreteOrder.reflects;
 exact (ArithmeticCheckerFacts.field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;ctx;t;A] 0 ty)|
 exact (ArithmeticFusedCapturedNumerics.normal_visible G O s wd small)]).
Let cut:derives G (Le c n):=ltac:(pose proof (and_right _ _ _ edge) as ask;
 pose (Q1:=ArithmeticTypingOffsetReamount.at_amount (target s) one I);
 pose proof (ArithmeticFusedFutureInsertionBinder.admissible G _ _ _ _ _ _ _
  (ArithmeticFusedFutureWindow.prefix _ _ _ st) ask) as mq;
 exact (ArithmeticTypingOffsetTransport.cutoff G Q1 n D c X mq ltac:(field ask))).
Let n0:=ArithmeticCallBounds.forget_successor G n (b m) dn.
Let bf:=ArithmeticFusedClosureBudget.bound G m (Succ q) F q1 storedF.
Let be:=ArithmeticFusedClosureBudget.bound G m q E (and_left _ _ _ origin0) (and_left _ _ _ old_state).
Let nf:derives G (ArithmeticHereditaryNormalSyntax.environment (K s) (Succ n) F):=ltac:(
 eapply ArithmeticFusedCapturedReturnNormal.unit;[exact room|exact (T.completion_model _ _ tr)|
 exact (M.map_model _ _ (T.map_conditions _ _ tr))|exact n0|eapply transitive;[exact cut|exact n0]|
 exact be|exact bf|exact mp|field old_env]).
Let images:=ArithmeticFusedCapturedReindexImages.captured G J W0 O S0 (prev s v) m (tick v) n D u V q k ctx E t A c F
 hw room n0 kk mp origin0.

Definition available:P.available G p w Z.
Proof.
 constructor;[exact physical|intros j;destruct j;cbn [P.law]].
 - exact en.
 - exact slot0.
 - exact edge.
 - exact look.
 - exact paid.
 - exact table.
 - exact q1.
 - exact cut.
 - exact mp.
 - exact (and_right _ _ _ (and_right _ _ _ image)).
 - exact nf.
 - exact images.
 - exact dn.
 - exact kk.
 - exact bf.
 - eapply transitive;[|exact wide];eapply transitive;[|exact wd];eapply transitive;[|exact small].
   unfold ArithmeticFusedZeroSelection.old;ArithmeticFusedZeroSelection.pick.
 - eapply (ArithmeticFusedLookupScopes.of_typing G O (K s) m k ctx t A);
  [exact mo|exact (C.source_conditions _ _ hw)|eapply transitive;[exact reserve|exact wd]|field room|exact ty].
Defined.
Definition at_image:derives G (env O S0 (dest (target s) s v e IT) (K s) m (Succ q) k ctx (Succ n) X F).
Proof.
 apply and_intro;[apply and_intro;[exact storedF|apply and_intro;[exact (P.environment G p w Z available)|exact images]]|].
 exact (ArithmeticFusedCapturedReindexClassifiers.all G O W0 S0 (prev s v) m q k ctx n D E c F hw en cut mp).
Defined.
End Unit.

Local Abbreviation owner:=P.owner.
Local Abbreviation stage:=P.stage.
Local Abbreviation src:=P.source_prefix.
Local Abbreviation obs:=P.observer.
Local Abbreviation term_origin p t A u V:=(mem (obs p) (K (owner p)) (src p) (prev (owner p) (stage p))
 (bound (owner p)) (tick (stage p)) (depth (stage p)) (context (stage p)) u V
 (P.index p) (P.count p) (P.original p) (P.previous p) t A).
Record request G p w Z t A u V:=Request {
 ready0:R.ready G (owner p) (stage p) w Z;
 original0:derives G (conditions (obs p));
 original_width:derives G (Le (ArithmeticFusedZeroSelection.old (obs p)) (width (owner p)));
 source_reserve:derives G (Le (ArithmeticOffsetIdentityBudget.reserve (obs p)) (width (owner p)));
 memory:derives G (term_origin p t A u V);
 valid_slots:derives G (P.law p P.Slots);
 requested:derives G (P.law p P.World);
 target_lookup:derives G (P.law p P.Lookup);
 remaining0:derives G (P.law p P.Paid) }.
Arguments ready0 {G p w Z t A u V} _.
Arguments original0 {G p w Z t A u V} _.
Arguments original_width {G p w Z t A u V} _.
Arguments source_reserve {G p w Z t A u V} _.
Arguments memory {G p w Z t A u V} _.
Arguments valid_slots {G p w Z t A u V} _.
Arguments requested {G p w Z t A u V} _.
Arguments target_lookup {G p w Z t A u V} _.
Arguments remaining0 {G p w Z t A u V} _.
Definition transport G H f p w Z t A u V (mv:ArithmeticFusedZeroFrameWitnesses.move G H f)
 (r:request G p w Z t A u V):request H (P.ren f p) (rn f w) (rn f Z) (rn f t) (rn f A) (rn f u) (rn f V).
Proof.
 constructor.
 - exact (R.transport G H f _ _ w Z mv (ready0 r)).
 - pose proof (mv _ (original0 r)) as h;rewrite conditions_rename in h;exact h.
 - pose proof (mv _ (original_width r)) as h;cbn [rename_formula] in h;rewrite ArithmeticFusedZeroSelectionActions.old_ren in h;exact h.
 - pose proof (mv _ (source_reserve r)) as h;cbn [rename_formula] in h;rewrite ArithmeticOffsetIdentityBudget.reserve_ren in h;exact h.
 - pose proof (mv _ (memory r)) as h;rewrite ArithmeticFusedCapturedMemory.origin_point_ren,ArithmeticFusedCapturedPrefix.target_ren in h;exact h.
 - rewrite <-P.law_ren;exact (mv _ (valid_slots r)).
 - rewrite <-P.law_ren;exact (mv _ (requested r)).
 - rewrite <-P.law_ren;exact (mv _ (target_lookup r)).
 - rewrite <-P.law_ren;exact (mv _ (remaining0 r)).
Defined.
Local Abbreviation up1:= (fun j:nat=>1+j).
Definition same p F:=Y.point (worker (owner p)) (bound (owner p)) (P.index p) (P.cutoff p)
 (depth (stage p)) (P.count p) (P.previous p) F.
Definition table0 p I:=ArithmeticTypingOffsetSetup.conditions (ArithmeticTypingOffsetReamount.at_amount
 (target (owner p)) (P.residual p) I).
Lemma table0_ren p I f:rename_formula f (table0 p I)=table0 (P.ren f p) (rn f I).
Proof. unfold table0;rewrite ArithmeticTypingOffsetSetup.conditions_rename,ArithmeticTypingOffsetReamount.at_amount_rename,target_ren;reflexivity. Qed.
Definition restored p I F:=env (obs p) (src p) (ArithmeticTypingOffsetReamount.at_amount (target (owner p)) (P.residual p) I)
 (K (owner p)) (bound (owner p)) (Succ (P.index p)) (P.count p) (P.original p) (Succ (depth (stage p))) (P.destination p) F.
Definition selected p I:=exists_block 1 (ArithmeticFusedCapturedReindexPhysical.limit (worker (owner p)) (P.previous p))
 (And (same (P.ren up1 p) (Var 0)) (restored (P.ren up1 p) (up 1 I) (Var 0))).
Definition cap p:=ArithmeticFiniteSetActions.capacity (Succ (Q.context_bound (target (owner p)))).
Definition result p:=exists_block 1 (cap p) (And (table0 (P.ren up1 p) (Var 0)) (selected (P.ren up1 p) (Var 0))).
Definition at_table G p w Z t A u V IT (r:request G p w Z t A u V) (table:derives G (table0 p IT)):
 derives G (selected p IT).
Proof.
 pose (b0:=ArithmeticFusedCapturedReindexPhysical.limit (worker (owner p)) (P.previous p)).
 pose proof (Y.captured G (owner p) (stage p) w Z (ready0 r) (obs p) (src p) (prev (owner p) (stage p))
   (P.index p) (P.count p) (P.original p) (P.previous p) t A u V (P.cutoff p) (P.insertion0 p) (P.destination p)
   (original_width r) (memory r) (requested r)) as found.
 unfold selected;eapply (ArithmeticBoundedBlockMapping.map_block 1 b0);[|exact found].
 apply and_intro;[apply here|].
 match goal with |-derives ?H _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 1 b0 G _ : ArithmeticFusedZeroFrameWitnesses.move G H up1) end.
 pose proof (transport _ _ _ _ _ _ _ _ _ _ mv r) as rr.
 pose (p':=P.ren up1 p).
 pose proof (mv _ table) as tt;rewrite table0_ren in tt.
 eapply (at_image _ (obs p') (src p') (owner p') (stage p') (up 1 w) (up 1 Z) (ready0 rr)
 (P.index p') (P.count p') (P.original p') (P.previous p') (up 1 t) (up 1 A) (up 1 u) (up 1 V)
 (P.cutoff p') (P.insertion0 p') (P.destination p') (P.seed p') (P.grade p') (P.residual p') (up 1 IT) (Var 0));
 [exact (original0 rr)|exact (original_width rr)|exact (source_reserve rr)|exact (memory rr)|exact (valid_slots rr)|
  exact (requested rr)|exact (target_lookup rr)|exact (remaining0 rr)|exact tt|apply here].
Defined.
Definition total G p w Z t A u V (r:request G p w Z t A u V):derives G (result p).
Proof.
 pose proof (R.facts (ready0 r) R.Started) as st.
 pose proof (ArithmeticTypingOffsetReamount.construct G (target (owner p)) (P.residual p)
  (ArithmeticFusedFutureWindow.prefix _ _ _ st)
  (ArithmeticFusedCapturedSlotSupport.credit G (owner p) (stage p) one (P.residual p) st (remaining0 r))) as selected_table.
 unfold result;eapply (ArithmeticBoundedBlockMapping.map_block 1 (cap p));[|exact selected_table].
 match goal with |-derives ?H _=>assert (installed:derives H (table0 (P.ren up1 p) (Var 0)))
 by (unfold table0;cbn [P.ren P.owner P.residual];rewrite <-target_ren;apply here) end.
 apply and_intro;[exact installed|].
 match goal with |-derives ?H _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 1 (cap p) G _ : ArithmeticFusedZeroFrameWitnesses.move G H up1) end.
 eapply at_table;[exact (transport _ _ _ _ _ _ _ _ _ _ mv r)|exact installed].
Defined.
Definition captured G p w Z t A u V (ready:R.ready G (owner p) (stage p) w Z)
 (mo:derives G (conditions (obs p))) (small:derives G (Le (ArithmeticFusedZeroSelection.old (obs p)) (width (owner p))))
 (reserve:derives G (Le (ArithmeticOffsetIdentityBudget.reserve (obs p)) (width (owner p))))
 (actual:derives G (ArithmeticFusedCapturedSlotOriginReturn.point (obs p) (K (owner p)) (interpretation (owner p)) (src p)
 (prev (owner p) (stage p)) (worlds (owner p) (stage p)) (bound (owner p)) (tick (stage p)) (P.seed p) (P.grade p)
 (depth (stage p)) (context (stage p)) u V (P.index p) (P.count p) (P.original p) (P.previous p) t A))
 (ask:derives G (P.law p P.World)) (lookup0:derives G (P.law p P.Lookup)) (paid0:derives G (P.law p P.Paid)):
 derives G (result p).
Proof. exact (total G p w Z t A u V (Request G p w Z t A u V ready mo small reserve
 (and_left _ _ _ actual) (and_right _ _ _ actual) ask lookup0 paid0)). Defined.
End ArithmeticFusedCapturedReindexEnvelope.
Print Assumptions ArithmeticFusedCapturedReindexEnvelope.at_image.
Print Assumptions ArithmeticFusedCapturedReindexEnvelope.total.
Print Assumptions ArithmeticFusedCapturedReindexEnvelope.captured.
