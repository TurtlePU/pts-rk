(** One strictly smaller application argument survives two appends in the same
    compact worker. The physical source selects the subsequent U_0 insertion
    and both offsets of the original argument and its original classifier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetParameters ArithmeticWorkerConstructionSetup ArithmeticFusedGradedLookup ArithmeticFusedGradedFunding
 ArithmeticFusedPrepaidAppends ArithmeticFusedPrepaidOlder ArithmeticFusedPrepaidBinderWorld ArithmeticFusedPrepaidBinderSlot
 ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureWindow ArithmeticFusedFutureGuardedFrame
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureLiftedReplay ArithmeticFusedCapturedNumerics ArithmeticFusedCapturedCompactImage
 ArithmeticFusedTerminalProductSorts ArithmeticFusedTerminalProductLift ArithmeticOffsetShiftEnvelopes ArithmeticFusedRankOneReplaySyntax
 ArithmeticFusedClosureBudget ArithmeticFusedApplicationRange ArithmeticFusedMemorySource ArithmeticFusedSourceRange
 ArithmeticTypingRowDescent ArithmeticFusedFutureSourceMemory ArithmeticFusedFutureFamilyBinder ArithmeticFusedMemoryPremise
 ArithmeticFusedFutureSourceReserve ArithmeticFusedPathBudget ArithmeticFusedReentryCarrier.
Module ArithmeticFusedPrepaidOlderBinder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module L:=ArithmeticFusedGradedLookup.ArithmeticFusedGradedLookup.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module C:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module O0:=ArithmeticFusedPrepaidOlder.ArithmeticFusedPrepaidOlder.
Module B0:=ArithmeticFusedPrepaidBinderWorld.ArithmeticFusedPrepaidBinderWorld.
Module B1:=ArithmeticFusedPrepaidBinderSlot.ArithmeticFusedPrepaidBinderSlot.
Module R:=ArithmeticTypingRowDescent.ArithmeticTypingRowDescent.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation one:=(Succ Zero).
Local Abbreviation s0:=(unary TSort (nc 0)).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation size:=ArithmeticFusedRankOneReplaySyntax.sibling.
Local Abbreviation rr s v t y:=(replaced (K s) one (depth v) (env v) t y).
Local Abbreviation row O Lt k D t A:=(ArithmeticCheckerFacts.fact Lt (R.carrier O)
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;D;t;A]).
Local Ltac field h:=first[exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].

Section Physical.
Context (G:list formula) (s:setup) (v:frame) (w Z e g:term) (r:C.ready G s v w Z).
Let n:=depth v. Let D:=context v. Let P:=target s. Let st:=C.facts r C.Started.
Let seed:=ArithmeticFusedGradedFunding.seed s.
Let price:=W.price (ArithmeticFusedFutureGuardedFrame.worlds s v).
Let world:=W.Parameters P (target_depth v) (Succ e) price.
Let model:=ArithmeticFusedFutureWindow.prefix G s v st.
Let X:=ArithmeticFusedCapturedNumerics.carrier s.
Local Abbreviation crossing A u T:=(B1.crossing P (target_depth v) e price seed (Succ g) n D A u T).

Definition selected A u T E i q (paid:derives G (Le g X))
 (current:derives G (L.state P seed g n D))
 (table:derives G (B0.selected world n D A))
 (small:derives G (Le A seed))
 (scope:derives G (ArithmeticCheckerFacts.fact (Q.scope_table P) (Succ (Q.scope_bound P)) Scope [n;A]))
 (cell:derives G (O0.cell (K s) (interpretation s) world seed (Succ g) n D (bound s) q E i u T)):
 derives G (And (get (K s) E i u) (crossing A u T)).
Proof.
 pose proof (L.room_at G P seed g _ (ArithmeticAdditionCancellation.extend_right _ _ _)
    (ArithmeticFusedGradedFunding.at_stage G s v w Z r g paid)) as room.
 pose proof (L.extend G P seed g n D A model room current small scope) as child.
 pose proof (eq_subst G (Succ n) (Add n one)
   (L.state (Q.rename_parameters S P) (shift_term seed) (shift_term (Succ g)) (Var 0) (shift_term (ext D A)))) as move.
 unfold inst in move;rewrite !L.state_sub,!Q.parameters_inst,!instantiate_shift_term in move.
 pose proof (move (symmetry _ _ _ (ArithmeticFusedCapturedCompactImage.plus_one G n)) child) as target_state.
 assert (got:derives G (get (K s) E i u)) by (field cell).
 pose proof (O0.read G (K s) (interpretation s) world seed (Succ g) n D (bound s) q E i u T u
    (ArithmeticFusedCapturedNumerics.worker_conditions G s v st) cell got) as answer.
 apply and_intro;[exact got|eapply B1.spend;[exact model|exact table|field answer|exact target_state|field cell]].
Defined.

Definition universe O f B t A q E u T z
 (window:derives G (Le (Succ e) (remaining v))) (paid:derives G (Le g X))
 (current:derives G (L.state P seed g n D)) (cells:derives G (Le (Succ (Succ q)) (bound s)))
 (base:derives G (ArithmeticFusedClosureBudget.stored (size (bound s)) q E))
 (bz:derives G (Le z (size (bound s))))
 (subject:derives G (rr s v t u)) (class:derives G (rr s v A T))
 (offer:derives G (ArithmeticFusedPrepaidAppends.offer O s v e seed g f B t A u)):
 derives G (And (get (K s) (ext (ext E u) z) one u) (crossing s0 u T)).
Proof.
 assert (first:derives G (Le (Succ q) (bound s))) by (eapply transitive;[apply successor_right,reflexive|exact cells]).
 pose proof (O0.capture G s v O (Succ e) seed (Succ g) f B t A E q u T st first base
    (and_right _ _ _ offer) subject class (and_left _ _ _ offer)) as older.
 assert (replay:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s) (K s)
   (bound s) (arity v) (domain v) n (env v))) by (field st).
 pose proof (O0.append G (physical s) (K s) (interpretation s) world seed (Succ g) n D (bound s) (Succ q)
   (ext E u) Zero u T z (and_left _ _ _ replay) older cells bz) as held.
 assert (run:derives G (Le one (duration s))).
 { eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|].
   eapply transitive;[exact window|]. eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact (C.facts r C.TimeRoom)]. }
 eapply selected;[exact paid|exact current|exact (B0.universe G s v w Z e r window)| |
   exact (ArithmeticTypingOffsetModels.old_scope_fact G P Scope _ model (ArithmeticFusedTerminalProductSorts.sort_scope G s v w Z r run))|exact held].
 eapply transitive;[exact (ArithmeticFusedTerminalProductSorts.sort_price G s v w Z r)|].
 eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact (ArithmeticOffsetShiftEnvelopes.source_envelope G (duration s) price price)].
Defined.

Definition physical O M j T Lt f B t A q E u V z
 (ih:derives G (ArithmeticFusedMemorySource.rows false (ArithmeticFusedApplicationRange.family s v w Z)
    (ArithmeticFusedMemorySource.Retained seed O) M (remaining v) j))
 (rows:derives G (R.state (origin s) j T Lt))
 (bt:derives G (Le T (R.pool_limit (origin s)))) (bl:derives G (Le Lt (R.pool_limit (origin s))))
 (function:derives G (row (origin s) Lt (arity v) (domain v) f B))
 (argument:derives G (row (origin s) Lt (arity v) (domain v) t A))
 (reach:derives G (Le (ArithmeticFusedSourceRange.reserve e M (Succ j)) (remaining v)))
 (grade:derives G (Le (Add g (Succ j)) (R.carrier (origin s))))
 (current:derives G (L.state P seed g n D))
 (memory:derives G (ArithmeticFusedFutureSourceMemory.memory O s v))
 (nf:derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) (binary TApp f t)))
 (cells:derives G (Le (Succ (Succ q)) (bound s)))
 (base:derives G (ArithmeticFusedClosureBudget.stored (size (bound s)) q E))
 (bz:derives G (Le z (size (bound s)))) (subject:derives G (rr s v t u)) (class:derives G (rr s v A V)):
 derives G (And (get (K s) (ext (ext E u) z) one u) (crossing s0 u V)).
Proof.
 pose proof (ArithmeticFusedPrepaidAppends.purchase G O s v w Z seed g M j T Lt e f B t A u r ih rows
    bt bl function argument reach grade current memory nf subject) as paid.
 pose proof (ArithmeticFusedSourceRange.debit G e M j one (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero _ _))) as debit.
 assert (window:derives G (Le (Succ e) (remaining v))).
 { eapply left_equality;[apply ArithmeticFusedTerminalProductLift.successor_cost|].
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|]. eapply transitive;[exact debit|exact reach]. }
 assert (raw:derives G (Le g (normal_bound (origin s)))).
 { apply ArithmeticDiscreteOrder.reflects.
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact (ArithmeticFusedPathBudget.descend G g j _ grade)]. }
 assert (time:derives G (Le g (duration s))).
 { eapply transitive;[exact raw|]. eapply transitive;[apply ArithmeticFusedFutureSourceReserve.normal|].
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact (C.facts r C.TimeRoom)]. }
 eapply universe;[exact window|eapply transitive;[exact time|apply ArithmeticFusedReentryCarrier.depth]|
   exact current|exact cells|exact base|exact bz|exact subject|exact class|exact paid].
Defined.
End Physical.
End ArithmeticFusedPrepaidOlderBinder.
Print Assumptions ArithmeticFusedPrepaidOlderBinder.selected.
Print Assumptions ArithmeticFusedPrepaidOlderBinder.physical.
