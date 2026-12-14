(** Lift the original terminal insertion below a computed compact domain.
    The extended edge uses the same table, cutoff successor and amount.
    No graded lookup in the terminal destination is used. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticContextConstructors ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetOrigin
 ArithmeticTypingOffsetParameters ArithmeticFixedOriginInterpretation ArithmeticOffsetShiftEnvelopes ArithmeticTermTowerBounds
 ArithmeticFactTransport ArithmeticHereditaryNormal ArithmeticHereditaryFunctionLeaves ArithmeticFusedBinderAssembly
 ArithmeticJointEnvironment ArithmeticTypedEnvironmentSyntax ArithmeticFusedPrepaidAlignedRows ArithmeticFusedPrepaidRows
 ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormalSetup ArithmeticWorkerConstructionSetup
 ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedFrame
 ArithmeticFusedFutureInsertionBinder ArithmeticFusedFutureInsertions ArithmeticFusedFutureInsertionEnvelope ArithmeticFusedFutureWindow
 ArithmeticFusedFutureGuardedLeaves ArithmeticFusedInsertionPaths ArithmeticFusedPathClosure ArithmeticFusedResidualObservation
 ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureObserverChoice ArithmeticFusedGradedFunding ArithmeticFusedCapturedReturnFrame ArithmeticFusedCapturedNumerics ArithmeticFusedReentryCarrier
 ArithmeticFusedTerminalProductSorts ArithmeticFusedTerminalDiagonal ArithmeticFusedTerminalNormalArgument.
Module ArithmeticFusedPrepaidTerminalLift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module V:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Module F:=ArithmeticFusedGradedFunding.ArithmeticFusedGradedFunding.
Module N:=ArithmeticFusedCapturedNumerics.ArithmeticFusedCapturedNumerics.
Module B:=ArithmeticFusedFutureInsertionBinder.ArithmeticFusedFutureInsertionBinder.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation sort:=(unary TSort).
Local Abbreviation expn:=ArithmeticOffsetShiftEnvelopes.exponent.
Local Abbreviation seed:=ArithmeticFixedOriginInterpretation.seed.
Local Abbreviation bk:=ArithmeticFusedFutureInsertionEnvelope.budget.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Ltac field h:=first[exact h|exact (and_left _ _ _ h)|let t:=constr:(and_right _ _ _ h) in field t].
Definition cost n D A h x:=Add (invoke Context [Succ n;ext D A]) (expn h x x).
Lemma cost_sub n D A h x f:subst_term f (cost n D A h x)=cost (subst_term f n) (subst_term f D)
 (subst_term f A) (subst_term f h) (subst_term f x).
Proof. unfold cost;cbn [subst_term];rewrite ArithmeticCallSyntax.invoke_subst,ArithmeticOffsetShiftEnvelopes.exponent_subst;reflexivity. Qed.
Lemma height:ArithmeticTermTowerBounds.height (cost (Var 0) (Var 1) (Var 2) (Var 3) (Var 4))<=1706.
Proof. vm_compute;lia. Qed.
Definition reprice G (P:W.parameters) b d I n D k Y (old:derives G (W.world P d I n D k Y))
 (room:derives G (W.room (W.Parameters (W.core P) (W.root P) (W.reach P) b))):
 derives G (W.world (W.Parameters (W.core P) (W.root P) (W.reach P) b) d I n D k Y).
Proof.
 apply and_intro;[|exact (and_right _ _ _ old)];pose proof (and_left _ _ _ old) as g.
 do 3 (apply and_intro;[field g|]);exact room.
Defined.
Section Physical.
Context (G:list formula) (s:setup) (v:frame) (w Z:term) (r:R.ready G s v w Z).
Let st:=R.facts r R.Started.
Context (reach:term).
Let q:=target s. Let p:=W.Parameters q (target_depth v) reach (W.price (worlds s v)). Let x:=N.carrier s.
Let n:=depth v. Let D:=context v.
Let mq:=ArithmeticFusedFutureWindow.prefix G s v st.
Let mk:=ArithmeticFusedTerminalDiagonal.compact_model G s v w Z r.
Let bd:derives G (Le D x):=transitive _ _ _ _ (ArithmeticFusedCapturedReturnFrame.physical _ _ _ st) (ArithmeticFusedReentryCarrier.data G _ _ _ _ _).
Let bn:derives G (Le n x):=transitive _ _ _ _ (ArithmeticFusedTerminalProductSorts.depth_bound G s v w Z r) (F.bound_in G s).
Let bh:=ArithmeticFusedReentryCarrier.depth G (origin s) (worker s) (duration s)
  (ArithmeticFusedFutureBinderChoice.data (worker s) (original_ctx s) (original_target s) (duration s))
  (ArithmeticFusedFutureObserverChoice.input (origin s) (worker s) (width s) (bound s) (price s)).
Definition lift A a av d I k Y A' seed0 g (nf:derives G (ArithmeticHereditaryNormalSyntax.normal (K s) n A))
 (gr:derives G (ArithmeticCheckerFacts.fact (Q.src_original q) (Succ (Q.src_bound q)) Natural [a;av]))
 (small:derives G (Le (sort a) (Q.src_bound q)))
 (valid:derives G (V.validity p seed0 g (node Zero n D A (sort a))))
 (edge:derives G (W.world p d I n D k Y)) (shifted:derives G (off q k d A A')):
 derives G (W.world p d I (Succ n) (ext D A) (Succ k) (ext Y A')).
Proof.
 pose proof (ArithmeticFusedTerminalNormalArgument.normal G s n A mk mq nf) as low.
 pose proof (ArithmeticFusedFutureGuardedLeaves.context_scope G s v st) as ctx.
 assert (ba:derives G (Le A x)).
 { eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [n;A] 1 nf)|].
   eapply transitive;[exact (N.normal_base G s)|exact (N.base_carrier G s)]. }
 pose (f:=fun i=>match i with 0=>n|1=>D|2=>A|3=>duration s|_=>x end).
 assert (subs:forall i,derives G (Le (f i) x)) by (intros [|[|[|[|i]]]];first[exact bn|exact bd|exact ba|exact bh|apply reflexive]).
 pose proof (ArithmeticTermTowerBounds.expression_bound (cost (Var 0) (Var 1) (Var 2) (Var 3) (Var 4)) G f x subs) as paid.
 rewrite cost_sub in paid.
 assert (bp:derives G (Le (cost n D A (duration s) x) (Q.src_bound q))) by
   (eapply transitive;[exact paid|eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone,height|exact (F.source_credit G s)]]).
 assert (child:derives G (ArithmeticCheckerFacts.fact (Q.scope_table q) (Succ (Q.scope_bound q)) Context [Succ n;ext D A])).
 { eapply ArithmeticContextConstructors.extension;[exact (ArithmeticTypingOffsetModels.scope_original _ _ mq)|exact ctx|
     exact (ArithmeticTypingOffsetCarrier.normal_subject G q n A mq low)|].
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[exact bp|exact (ArithmeticTypingOffsetModels.source_scope_bound _ _ mq)]]. }
 pose proof (and_right _ _ _ edge) as plain.
 pose proof (B.grade_shift G q d I n D k Y a av mq plain ctx gr small) as ss.
 assert (ask:derives G (W.possible p n D A (sort a) d I k Y A' (sort a))) by (apply and_intro;[exact edge|apply and_intro;assumption]).
 assert (charge:derives G (Le (Add Zero d) (W.reach p))) by (eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|field (and_left _ _ _ edge)]).
 pose proof (ArithmeticFusedInsertionPaths.edge G p Zero n D A (sort a) d I k Y A' (sort a) charge ask) as ordinary.
 pose proof (V.edge G p seed0 g (node Zero n D A (sort a)) Zero n D A (sort a) d I k Y A' (sort a)
    valid (ArithmeticFusedPathClosure.identity _ _ _ _ (and_left _ _ _ ordinary)) charge ask) as ht.
 pose proof (B.extend G q d I n D k Y A A' a av mq plain child shifted low gr ht) as next.
 pose (wide:=W.Parameters q (W.root p) (W.reach p) x).
 assert (room:derives G (W.room wide)).
 { apply and_intro;[field (and_left _ _ _ edge)|].
   eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;[exact bp|]].
   eapply transitive;[exact (ArithmeticTypingOffsetModels.source_scope_bound _ _ mq)|].
   eapply transitive;apply ArithmeticAdditionCancellation.extend_right. }
 pose proof (reprice G p x d I n D k Y edge room) as wi.
 pose proof (W.lift G wide d I n D k Y A A' mq wi next child shifted bn ba) as lifted.
 exact (reprice G wide (W.price p) d I (Succ n) (ext D A) (Succ k) (ext Y A') lifted ltac:(field (and_left _ _ _ edge))).
Defined.
(** Apply the actual strict domain-row observation to the compact pair.
    The captured domain evaluator supplies the two replacement rows and
    their high typing. The aligned substitution supplies environment normality. *)
Definition from_row O L k0 C E A X S a av seed0 g d I cut Y X'
 (payload:= (ArithmeticFusedPrepaidRows.Parameters (K s) q (target_depth v)
   (W.price (worlds s v)) seed0 g,L))
 (ih:derives G (ArithmeticFusedPrepaidAlignedRows.spec O payload k0 C reach g A (sort a)))
 (env:derives G (ArithmeticJointEnvironment.environment O (K s) (interpretation s) L Zero k0 C n D E))
 (slots:derives G (ArithmeticFusedPrepaidRows.C.slots (K s) (interpretation s) p seed0 g n D E))
 (subj:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K s) Zero n E A X))
 (class:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K s) Zero n E (sort a) S))
 (high:derives G (ArithmeticTypedEnvironmentSyntax.typing (interpretation s) n D X (sort a)))
 (gr:derives G (ArithmeticCheckerFacts.fact (Q.src_original q) (Succ (Q.src_bound q)) Natural [a;av]))
 (small:derives G (Le (sort a) (Q.src_bound q))) (edge:derives G (W.world p d I n D cut Y))
 (image:derives G (off q cut d X X')):
 derives G (W.world p d I (Succ n) (ext D X) (Succ cut) (ext Y X')).
Proof.
 pose proof (ArithmeticHereditaryFunctionLeaves.sort_value _ _ _ _ _ _ _ (ArithmeticFusedBinderAssembly.functional G (K s) mk) class) as eq.
 assert (same:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K s) Zero n E (sort a) (sort a))).
 { eapply ArithmeticFactTransport.transport;[|exact class].
   repeat first[split|apply eq_reflexivity|exact (symmetry _ _ _ eq)|exact tt]. }
 eapply (lift X a av d I cut Y X' seed0 g);[|exact gr|exact small| |exact edge|exact image].
 - eapply ArithmeticHereditaryNormal.replace_normal;[exact mk|exact subj|exact (and_left _ _ _ (and_right _ _ _ env))].
 - exact (ArithmeticFusedPrepaidAlignedRows.use G O payload k0 C reach g A (sort a) n D E X (sort a) ih env slots subj same high).
Defined.
End Physical.
End ArithmeticFusedPrepaidTerminalLift.
Print Assumptions ArithmeticFusedPrepaidTerminalLift.from_row.
