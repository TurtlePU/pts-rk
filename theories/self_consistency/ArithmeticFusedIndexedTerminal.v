(** Observe an open codomain at the ordinary insertion lifted on its own table. *)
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
 ArithmeticFusedTerminalProductSorts ArithmeticFusedTerminalDiagonal ArithmeticFusedTerminalNormalArgument ArithmeticSuccessorDeductions ArithmeticTypingOffsetSetup ArithmeticFusedFutureEntry ArithmeticNormalizedProgram ArithmeticFusedPrepaidTerminalLift ArithmeticFusedTerminalApplication ArithmeticFusedIndexedRows ArithmeticFusedIndexedRowsUse ArithmeticFusedIndexedReserve ArithmeticFusedGradedLookup.
Module ArithmeticFusedIndexedTerminal.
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
Module T0:=ArithmeticFusedPrepaidTerminalLift.ArithmeticFusedPrepaidTerminalLift.
Module X:=ArithmeticFusedIndexedRows.ArithmeticFusedIndexedRows.
Module U:=ArithmeticFusedIndexedRowsUse.ArithmeticFusedIndexedRowsUse.
Local Abbreviation ctx q n D:=(ArithmeticCheckerFacts.fact (Q.scope_table q) (Succ (Q.scope_bound q)) Context [n;D]).
Local Abbreviation num q a i:=(ArithmeticCheckerFacts.fact (Q.src_original q) (Succ (Q.src_bound q)) Natural [a;i]).
Local Abbreviation nf q n A:=(ArithmeticCheckerFacts.fact (Q.src_aux q) (Succ (Q.src_bound q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;A]).
Local Abbreviation ty q n D u A:=(ArithmeticTypedEnvironmentSyntax.typing (ArithmeticFusedFutureEntry.readout q) n D u A).
Local Abbreviation cert:=ArithmeticTypingOffsetSetup.conditions.
Definition lift G (P:W.parameters) x n D A a av seed0 g delta it cut Y X'
 (mq:derives G (cert (W.core P))) (bn:derives G (Le n x)) (ba:derives G (Le A x))
 (wide:derives G (W.room (W.Parameters (W.core P) (W.root P) (W.reach P) x)))
 (parent:derives G (ctx (W.core P) n D)) (child:derives G (ctx (W.core P) (Succ n) (ext D A)))
 (normal:derives G (nf (W.core P) n A)) (gr:derives G (num (W.core P) a av))
 (small:derives G (Le (sort a) (Q.src_bound (W.core P))))
 (domain:derives G (V.validity P seed0 g (node Zero n D A (sort a))))
 (edge:derives G (W.world P delta it n D cut Y)) (image:derives G (off (W.core P) cut delta A X')):
 derives G (W.world P delta it (Succ n) (ext D A) (Succ cut) (ext Y X')).
Proof.
 destruct P as [q root reach original_price].
 pose (P:=W.Parameters q root reach original_price).
 pose (big:=W.Parameters q root reach x).
 pose proof (and_right _ _ _ edge) as plain.
 pose proof (B.grade_shift G q delta it n D cut Y a av mq plain parent gr small) as gs.
 assert (query:derives G (W.possible P n D A (sort a) delta it cut Y X' (sort a)))
 by (apply and_intro;[exact edge|apply and_intro;assumption]).
 pose proof (ArithmeticFusedTerminalApplication.observe _ P seed0 g n D A (sort a) delta it cut Y X' (sort a) domain query) as ht.
 pose proof (B.extend G q delta it n D cut Y A X' a av mq plain child image normal gr ht) as next.
 pose proof (W.lift G big delta it n D cut Y A X' mq (T0.reprice G P x delta it n D cut Y edge wide)
  next child image bn ba) as lifted.
 exact (T0.reprice G big original_price delta it (Succ n) (ext D A) (Succ cut) (ext Y X') lifted
  ltac:(field (and_left _ _ _ edge))).
Defined.
Definition open_codomain G P n D A Z b bv seed0 g delta it cut Y A' Z'
 (mq:derives G (cert (W.core P))) (child:derives G (ctx (W.core P) (Succ n) (ext D A)))
 (gr:derives G (num (W.core P) b bv)) (small:derives G (Le (sort b) (Q.src_bound (W.core P))))
 (body:derives G (V.validity P seed0 g (node Zero (Succ n) (ext D A) Z (sort b))))
 (edge:derives G (W.world P delta it (Succ n) (ext D A) (Succ cut) (ext Y A')))
 (image:derives G (off (W.core P) (Succ cut) delta Z Z')):
 derives G (ty (W.core P) (Succ (Add n delta)) (ext Y A') Z' (sort b)).
Proof.
 pose proof (B.grade_shift _ (W.core P) delta it (Succ n) (ext D A) (Succ cut) (ext Y A') b bv
   mq (and_right _ _ _ edge) child gr small) as bb.
 assert (ask:derives G (W.possible P (Succ n) (ext D A) Z (sort b) delta it (Succ cut) (ext Y A') Z' (sort b)))
 by (apply and_intro;[exact edge|apply and_intro;assumption]).
 pose proof (ArithmeticFusedTerminalApplication.observe _ P seed0 g (Succ n) (ext D A) Z (sort b)
  delta it (Succ cut) (ext Y A') Z' (sort b) body ask) as out.
 eapply ArithmeticFactTransport.transport;[|exact out].
 repeat first[split|apply eq_reflexivity|exact tt|apply ArithmeticSuccessorDeductions.left_successor|apply symmetry,ArithmeticSuccessorDeductions.left_successor].
Defined.
Definition carrier_room G s root reach pr delta it n D k Y (q:=target s) (x:=N.carrier s)
 (mq:derives G (cert q)) (edge:derives G (W.world (W.Parameters q root reach pr) delta it n D k Y)):
 derives G (W.room (W.Parameters q root reach x)).
Proof.
 pose proof (ArithmeticFusedReentryCarrier.depth G (origin s) (worker s) (duration s)
  (ArithmeticFusedFutureBinderChoice.data (worker s) (original_ctx s) (original_target s) (duration s))
  (ArithmeticFusedFutureObserverChoice.input (origin s) (worker s) (width s) (bound s) (price s))) as bh.
 pose (f:=fun i=>match i with 3=>duration s|_=>x end).
 assert (subs:forall i,derives G (Le (f i) x)) by
  (intros [|[|[|[|i]]]];first [exact bh|apply reflexive]).
 pose proof (ArithmeticTermTowerBounds.expression_bound (T0.cost (Var 0) (Var 1) (Var 2) (Var 3) (Var 4)) G f x subs) as paid.
 rewrite T0.cost_sub in paid.
 assert (bp:derives G (Le (T0.cost x x x (duration s) x) (Q.src_bound q))) by
   (eapply transitive;[exact paid|eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone,T0.height|exact (F.source_credit G s)]]).
 apply and_intro;[field (and_left _ _ _ edge)|].
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;[exact bp|]].
 eapply transitive;[exact (ArithmeticTypingOffsetModels.source_scope_bound _ _ mq)|].
 eapply transitive;apply ArithmeticAdditionCancellation.extend_right.
Defined.
Section Rows.
Context (G:list formula) (s:setup) (O:ArithmeticHereditaryNormalSetup.parameters)
 (root reach pr seed0 g0 depth0 h h' k C n D E E' A Z a b ia ib X0 Z0 delta it cut Y X' Z':term).
Let q:=target s. Let P:=W.Parameters q root reach pr.
Let p:=X.R.Parameters (K s) q root pr seed0 g0.
Let grade:=Add g0 depth0. Let next:=Add g0 (Succ depth0).
Local Abbreviation env k0 C0 n0 D0 E0:=(X.J.environment O (K s) (ArithmeticFusedFutureEntry.readout q)
   (X.K.worker_bound (K s)) Zero k0 C0 n0 D0 E0).
Local Abbreviation slots hz k0 C0 n0 D0 E0:=(X.X.slots O (K s) (X.R.world p hz) seed0 (X.top O p) k0 C0 n0 D0 E0).
Local Abbreviation run n0 E0 t u:=(ArithmeticTypedEnvironmentSyntax.replaced (K s) Zero n0 E0 t u).
Definition rows
 (mk:derives G (ArithmeticHereditaryNormalSetup.conditions (K s))) (mq:derives G (cert q))
 (depth_next:derives G (Le (Succ depth0) (X.T.carrier O)))
 (space:derives G (Le (Add (X.T.carrier O) reach) (Add depth0 h))) (span:derives G (Le h (Q.amount q)))
 (paid:derives G (Eq h (Add (Succ Zero) h')))
 (st:derives G (X.L.state q seed0 grade n D)) (st':derives G (X.L.state q seed0 next (Succ n) (ext D X0)))
 (joint:derives G (env k C n D E)) (joint':derives G (env (Succ k) (ext C A) (Succ n) (ext D X0) E'))
 (ss:derives G (slots h k C n D E)) (ss':derives G (slots h' (Succ k) (ext C A) (Succ n) (ext D X0) E'))
 (domain:derives G (X.spec O p k C reach depth0 A (sort a)))
 (body:derives G (X.spec O p (Succ k) (ext C A) reach (Succ depth0) Z (sort b)))
 (ra:derives G (run n E A X0)) (rsa:derives G (run n E (sort a) (sort a)))
 (rz:derives G (run (Succ n) E' Z Z0)) (rsb:derives G (run (Succ n) E' (sort b) (sort b)))
 (ha:derives G (ty q n D X0 (sort a))) (hb:derives G (ty q (Succ n) (ext D X0) Z0 (sort b)))
 (na:derives G (num q a ia)) (nb:derives G (num q b ib))
 (sa:derives G (Le (sort a) (Q.src_bound q))) (sb:derives G (Le (sort b) (Q.src_bound q)))
 (edge:derives G (W.world P delta it n D cut Y))
 (xa:derives G (off q cut delta X0 X')) (zb:derives G (off q (Succ cut) delta Z0 Z')):
 derives G (ty q (Succ (Add n delta)) (ext Y X') Z' (sort b)).
Proof.
 assert (bd:derives G (Le depth0 (X.T.carrier O))) by
 (eapply transitive;[apply successor_right,reflexive|exact depth_next]).
 pose proof (U.use G O p k C reach depth0 A (sort a) domain h n D E X0 (sort a)
  bd space span st joint ss ra rsa ha) as domain_ok.
 assert (smaller:derives G (Le h' (Q.amount q))).
 { eapply transitive;[|exact span];eapply right_equality;[apply symmetry;exact paid|apply ArithmeticDigitBounds.extend_left]. }
 pose proof (U.use G O p (Succ k) (ext C A) reach (Succ depth0) Z (sort b) body h' (Succ n) (ext D X0) E' Z0 (sort b)
  depth_next (ArithmeticFusedIndexedReserve.remainder _ _ _ _ _ _ space paid) smaller st' joint' ss' rz rsb hb) as body_ok.
 pose proof (ArithmeticHereditaryNormal.replace_normal _ _ _ _ _ _ _ mk ra (and_left _ _ _ (and_right _ _ _ joint))) as nx.
 pose proof (ArithmeticFusedTerminalNormalArgument.normal G s n X0 mk mq nx) as low.
 assert (bounds:forall i, i<2->derives G (Le (nth i [n;X0] Zero) (N.carrier s))).
 { intros i bi;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [n;X0] i nx)|].
   eapply transitive;[exact (N.normal_base G s)|exact (N.base_carrier G s)]. }
 pose proof (and_left _ _ _ (and_right _ _ _ st)) as parent.
 pose proof (and_left _ _ _ (and_right _ _ _ st')) as child.
 eapply (open_codomain G P n D X0 Z0 b ib seed0 next delta it cut Y X' Z');[exact mq|exact child|exact nb|exact sb|exact body_ok| |exact zb].
 eapply (lift G P (N.carrier s) n D X0 a ia seed0 grade);[exact mq|exact (bounds 0 ltac:(lia))|exact (bounds 1 ltac:(lia))|
  exact (carrier_room G s root reach pr delta it n D cut Y mq edge)|exact parent|exact child|exact low|exact na|exact sa|exact domain_ok|exact edge|exact xa].
Defined.
End Rows.
End ArithmeticFusedIndexedTerminal.
Print Assumptions ArithmeticFusedIndexedTerminal.open_codomain.
Print Assumptions ArithmeticFusedIndexedTerminal.rows.
