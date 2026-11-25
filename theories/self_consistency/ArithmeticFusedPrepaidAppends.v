(** Two compact appends at a common physical destination retain the strict
    caller's argument at index one until a later binder consumes its credit. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticFormulaActions ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryConstructors ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerConstructionSetup ArithmeticFusedClosureBudget ArithmeticFusedClosureEnvironment ArithmeticFusedAtomicAppendBudget
 ArithmeticFusedRankOneReplaySyntax ArithmeticFusedMixedTelescope ArithmeticFusedCapturedSlots ArithmeticFusedInsertionPaths
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureWindow ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedMemoryPremise ArithmeticFusedTerminalReserve ArithmeticFusedPrepaidArgument ArithmeticFusedFutureFamilyContext
 ArithmeticFusedFutureGuardedCompletion ArithmeticFusedCapturedNumerics ArithmeticFusedFutureLiftedReplay
 ArithmeticFusedGradedLookup ArithmeticFusedCapturedSlotEdge ArithmeticFusedCapturedCompactImage ArithmeticFusedResidualVariable
 ArithmeticFusedResidualObservation ArithmeticFusedTerminalProductLift ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin
 ArithmeticTypingOffsetSetup ArithmeticFactTransport ArithmeticFusedFutureEntry ArithmeticNormalizedProgram
 ArithmeticTypingRowDescent ArithmeticPositiveMonotonicity ArithmeticFusedGradedCaptureBody ArithmeticFusedPhysicalPrices
 ArithmeticFusedComputedArgument ArithmeticFusedFutureSourceNormality ArithmeticFusedFutureTypingDepth
 ArithmeticFusedApplicationRange ArithmeticFusedMemorySource ArithmeticFusedSourceRange ArithmeticFusedFutureSourceMemory
 ArithmeticFusedFutureFamilyBinder.
Module ArithmeticFusedPrepaidAppends.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module L:=ArithmeticFusedGradedLookup.ArithmeticFusedGradedLookup.
Module C:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module M:=ArithmeticFusedMemoryPremise.ArithmeticFusedMemoryPremise.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation at_window s v h:=(ArithmeticFusedFutureGuardedFrame.worlds s (ArithmeticFusedFutureWindow.narrow v h Zero)).
Local Abbreviation one:=(Succ Zero).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation size:=ArithmeticFusedRankOneReplaySyntax.sibling.
Local Abbreviation stored:=ArithmeticFusedClosureBudget.stored.
Local Abbreviation budget:=ArithmeticFusedAtomicAppendBudget.budget.
Local Abbreviation rr s v t y:=(replaced (K s) one (depth v) (env v) t y).
Local Abbreviation slots:=ArithmeticFusedCapturedSlots.slots.
Local Abbreviation valid p seed g n D u A:=(ArithmeticFusedResidualObservation.validity p seed g
 (ArithmeticFusedInsertionPaths.node Zero n D u A)).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].

Definition lookup G S K0 m q E x z (room:derives G (ArithmeticFusedRankOneReplaySyntax.room S K0 m))
 (credit:derives G (Le (Succ (Succ q)) m)) (base:derives G (stored (size m) q E))
 (bx:derives G (Le x (size m))) (bz:derives G (Le z (size m))):
 derives G (And (stored (size m) (Succ (Succ q)) (ext (ext E x) z)) (get K0 (ext (ext E x) z) one x)).
Proof.
 assert (c:derives G (Le (Succ q) m)) by (eapply transitive;[apply successor_right,reflexive|exact credit]).
 pose proof (ArithmeticFusedClosureBudget.step G m q E x c base bx) as first.
 pose proof (ArithmeticFusedClosureBudget.step G m (Succ q) (ext E x) z credit (and_left _ _ _ first) bz) as second.
 pose proof (ArithmeticFusedAtomicAppendBudget.lookups G S K0 m room) as head.
 pose proof (ArithmeticFusedClosureEnvironment.value_bound G m) as value.
 assert (unit:derives G (Le one (budget m))).
 { eapply transitive;[|apply ArithmeticFusedAtomicAppendBudget.original].
   eapply transitive;[|exact c];apply ArithmeticSuccessorDeductions.successor_monotone,zero. }
 assert (mk:derives G (conditions K0)) by (field room).
 apply and_intro;[exact (and_left _ _ _ second)|].
 eapply ArithmeticHereditaryConstructors.get_successor;[exact (worker_model _ _ mk)| |].
 - eapply ArithmeticHereditaryConstructors.get_zero;[exact (worker_model _ _ mk)|].
   eapply ArithmeticFusedMixedTelescope.get_room;[exact head|exact (and_right _ _ _ first)|apply zero|eapply transitive;[exact bx|exact value]].
 - eapply ArithmeticFusedMixedTelescope.get_room;[exact head|exact (and_right _ _ _ second)|exact unit|eapply transitive;[exact bx|exact value]].
Defined.

Local Abbreviation row O Lt k D t A:=(ArithmeticCheckerFacts.fact Lt (ArithmeticTypingRowDescent.carrier O)
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;D;t;A]).
Definition offer O s v e seed g f B t A u:=And
 (M.answer O s v (Succ e) seed (Succ g) f B t A) (Le u (size (bound s))).

(** Each capture can pay at its own strict source stage. Only the destination,
    compact worker, grade and requested reach are shared at the two appends. *)
Definition purchase G O s v w Z seed g M0 j T Lt e f B t A u (ready:C.ready G s v w Z)
 (ih:derives G (ArithmeticFusedMemorySource.rows false (ArithmeticFusedApplicationRange.family s v w Z)
    (ArithmeticFusedMemorySource.Retained seed O) M0 (remaining v) j))
 (rows:derives G (ArithmeticTypingRowDescent.state (origin s) j T Lt))
 (bt:derives G (Le T (ArithmeticTypingRowDescent.pool_limit (origin s))))
 (bl:derives G (Le Lt (ArithmeticTypingRowDescent.pool_limit (origin s))))
 (function:derives G (row (origin s) Lt (arity v) (domain v) f B))
 (argument:derives G (row (origin s) Lt (arity v) (domain v) t A))
 (reach:derives G (Le (ArithmeticFusedSourceRange.reserve e M0 (Succ j)) (remaining v)))
 (grade:derives G (Le (Add g (Succ j)) (ArithmeticTypingRowDescent.carrier (origin s))))
 (root:derives G (L.state (target s) seed g (depth v) (context v)))
 (memory:derives G (ArithmeticFusedFutureSourceMemory.memory O s v))
 (nf:derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) (binary TApp f t)))
 (subj:derives G (rr s v t u)):derives G (offer O s v e seed g f B t A u).
Proof.
 apply and_intro.
 - exact (ArithmeticFusedTerminalReserve.operands G O s v w Z seed g M0 j T Lt e f B t A ready ih rows bt bl
     function argument reach grade root memory nf).
 - pose proof (C.facts ready C.OriginModel) as mo;pose proof (C.facts ready C.Started) as started.
   assert (orig:derives G (typing (origin s) (arity v) (domain v) t A)).
   { apply and_intro;[exact (and_left _ _ _ argument)|].
     eapply ArithmeticPositiveMonotonicity.use_included;[exact (ArithmeticTypingRowDescent.original_rows G _ _ _ _ mo rows)|
       exact (and_left _ _ _ argument)|exact (and_right _ _ _ argument)]. }
   pose proof (ArithmeticFusedFutureSourceNormality.original G s v _ _ mo started orig) as reserved.
   pose proof (ArithmeticFusedFutureTypingDepth.original_fact G s v _ _ started reserved) as ty.
   pose proof (ArithmeticFusedGradedCaptureBody.initial G s v w Z ready) as initial.
   eapply and_left;exact (ArithmeticFusedComputedArgument.value G (local s v) t u initial
     (and_intro _ _ _ (ArithmeticFusedPhysicalPrices.source_bound G s v w Z ready t A 2 ty)
       (and_left _ _ _ (ArithmeticFusedPhysicalPrices.source_scopes G s v w Z ready t A ty))) subj).
Defined.

Section Test.
Context (G:list formula) (s:setup) (v:frame) (e seed g:term).
Local Abbreviation p:=(at_window s v (Succ e)).
Local Abbreviation n:=(depth v).
Local Abbreviation D:=(context v).
Variables (st:derives G (start s v)).
Let mk:=ArithmeticFusedCapturedNumerics.worker_conditions G s v st.
Let mj:=ArithmeticFusedFutureGuardedCompletion.target_model G s v st.
Variables (o1 o2:parameters) (E x X z Z q f B t A f' B' t' A':term)
 (old:derives G (slots (K s) (interpretation s) p seed (Succ g) n D E))
 (credit:derives G (Le (Succ (Succ q)) (bound s))) (base:derives G (stored (size (bound s)) q E))
 (sx:derives G (rr s v t x)) (tx:derives G (rr s v A X))
 (sz:derives G (rr s v t' z)) (tz:derives G (rr s v A' Z))
 (first:derives G (offer o1 s v e seed g f B t A x))
 (second:derives G (offer o2 s v e seed g f' B' t' A' z)).
Local Abbreviation all_slots:=(slots (K s) (interpretation s) p seed (Succ g) n D (ext (ext E x) z)).
Definition twice:derives G (And all_slots (And (get (K s) (ext (ext E x) z) one x)
 (And (typing (interpretation s) n D x X) (stored (size (bound s)) (Succ (Succ q)) (ext (ext E x) z))))).
Proof.
 pose proof (ArithmeticFusedPrepaidArgument.selected G o1 s v (Succ e) seed (Succ g) f B t A x X mk sx tx (and_left _ _ _ first)) as ht.
 pose proof (ArithmeticFusedPrepaidArgument.selected G o2 s v (Succ e) seed (Succ g) f' B' t' A' z Z mk sz tz (and_left _ _ _ second)) as hz.
 pose proof (ArithmeticFusedTerminalReserve.named G o1 s v (Succ e) seed (Succ g) f B t A x X mk sx tx (and_left _ _ _ first)) as vx.
 pose proof (ArithmeticFusedTerminalReserve.named G o2 s v (Succ e) seed (Succ g) f' B' t' A' z Z mk sz tz (and_left _ _ _ second)) as vz.
 assert (replay:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s) (K s)
   (bound s) (arity v) (domain v) n (env v))) by (field st).
 pose proof (lookup G (physical s) (K s) (bound s) q E x z (and_left _ _ _ replay) credit base (and_right _ _ _ first) (and_right _ _ _ second)) as got.
 apply and_intro.
 - eapply ArithmeticFusedCapturedSlots.append;[exact mk|exact mj| |exact hz|exact vz].
   eapply ArithmeticFusedCapturedSlots.append;[exact mk|exact mj|exact old|exact ht|exact vx].
 - apply and_intro;[exact (and_right _ _ _ got)|apply and_intro;[exact ht|exact (and_left _ _ _ got)]].
Defined.
Variables (decl I y B1:term)
 (fund:derives G (L.room (target s) seed g)) (current:derives G (L.state (target s) seed g n D))
 (bd:derives G (Le decl seed))
 (sc:derives G (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.scope_table (target s))
   (Succ (ArithmeticTypingOffsetParameters.scope_bound (target s))) Scope [n;decl]))
 (edge:derives G (W.world p one I n D Zero (ext D decl)))
 (left:derives G (ArithmeticTypingOffsetOrigin.offset (target s) Zero one x y))
 (right:derives G (ArithmeticTypingOffsetOrigin.offset (target s) Zero one X B1)).
Definition later:derives G (And (typing (interpretation s) (Succ n) (ext D decl) y B1)
 (valid (at_window s v e) seed (Succ g) (Succ n) (ext D decl) y B1)).
Proof.
 pose proof twice as stored_pair.
 pose proof (ArithmeticFusedCapturedSlots.use G (K s) (interpretation s) p seed (Succ g)
   n D (ext (ext E x) z) one x X (and_left _ _ _ stored_pair)
   (and_left _ _ _ (and_right _ _ _ stored_pair))
   (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ stored_pair)))) as held.
 pose proof (L.extend G (target s) seed g n D decl (ArithmeticFusedFutureWindow.prefix G s v st)
   fund current bd sc) as child.
 pose proof (ArithmeticFusedCapturedCompactImage.plus_one G n) as depth1.
 assert (look:derives G (L.state (target s) seed (Succ g) (Add n one) (ext D decl))).
 { pose proof (eq_subst G (Succ n) (Add n one)
    (L.state (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S (target s)) (shift_term seed)
       (shift_term (Succ g)) (Var 0) (shift_term (ext D decl)))) as change.
   unfold inst in change;rewrite !L.state_sub,!ArithmeticTypingOffsetParameters.parameters_inst,!instantiate_shift_term in change.
   exact (change (symmetry _ _ _ depth1) child). }
 assert (paid:derives G (Le (Add one e) (Succ e))) by
  (eapply left_equality;[apply symmetry,ArithmeticFusedTerminalProductLift.successor_cost|apply reflexive]).
 pose proof (ArithmeticFusedCapturedSlotEdge.step G (target s) (target_depth v) (Succ e) (W.price p) seed (Succ g)
    n D x X one I Zero (ext D decl) y B1 (target_depth v) e held edge look left right (reflexive G _) paid) as r.
 apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ r)].
   split;[exact depth1|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - exact (ArithmeticFusedResidualVariable.move_root G (at_window s v e) seed (Succ g) (Add n one) (ext D decl) y B1
     (Succ n) y B1 depth1 (eq_reflexivity _ _) (eq_reflexivity _ _) (and_right _ _ _ r)).
Defined.
End Test.
End ArithmeticFusedPrepaidAppends.
Print Assumptions ArithmeticFusedPrepaidAppends.purchase.
Print Assumptions ArithmeticFusedPrepaidAppends.twice.
Print Assumptions ArithmeticFusedPrepaidAppends.later.
