(** Follow one computed argument through subsequent compact appends. The later
    cells can come from other calls: only their compact storage price enters. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryConstructors ArithmeticTypedEnvironmentSyntax ArithmeticFactTransport
 ArithmeticEnvironmentLookupFunctionality ArithmeticFusedClosureBudget ArithmeticFusedClosureEnvironment
 ArithmeticFusedAtomicAppendBudget ArithmeticFusedRankOneReplaySyntax ArithmeticFusedMixedTelescope
 ArithmeticFusedFutureFrameEntries ArithmeticWorkerConstructionSetup ArithmeticFusedFutureGuardedFrame
 ArithmeticFusedFutureWindow ArithmeticFusedFutureGuardedWorld ArithmeticFusedResidualVariable ArithmeticFusedResidualObservation
 ArithmeticFusedInsertionPaths ArithmeticFusedCapturedNumerics ArithmeticFusedFutureLiftedReplay ArithmeticFusedMemoryPremise
 ArithmeticFusedPrepaidArgument ArithmeticFusedPrepaidSlotScope ArithmeticFusedTerminalReserve ArithmeticFusedGradedLookup
 ArithmeticFusedCapturedSlotEdge ArithmeticTypingOffsetOrigin ArithmeticFusedFutureEntry ArithmeticFusedTerminalProductLift.
Module ArithmeticFusedPrepaidOlder.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation size:=ArithmeticFusedRankOneReplaySyntax.sibling.
Local Abbreviation budget:=ArithmeticFusedAtomicAppendBudget.budget.
Local Abbreviation stored:=ArithmeticFusedClosureBudget.stored.
Local Abbreviation valid p seed g n D x A:=(ArithmeticFusedResidualObservation.validity p seed g
 (ArithmeticFusedInsertionPaths.node Zero n D x A)).
Local Abbreviation sc:=ArithmeticFusedPrepaidSlotScope.pair.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].

Definition cell K0 J p seed g n D m q E i x A:=And (stored (size m) q E) (And (Le (Succ i) q)
 (And (Le x (size m)) (And (get K0 E i x) (And (typing J n D x A)
 (And (sc (W.core p) n x A) (valid p seed g n D x A)))))).

Definition capture G s v O h seed g f B t T E q x A
 (st:derives G (start s v)) (credit:derives G (Le (Succ q) (bound s)))
 (base:derives G (stored (size (bound s)) q E)) (bx:derives G (Le x (size (bound s))))
 (subj:derives G (replaced (K s) one (depth v) (env v) t x))
 (class:derives G (replaced (K s) one (depth v) (env v) T A))
 (pair:derives G (ArithmeticFusedMemoryPremise.answer O s v h seed g f B t T)):
 derives G (cell (K s) (interpretation s) (ArithmeticFusedFutureGuardedFrame.worlds s (ArithmeticFusedFutureWindow.narrow v h Zero))
   seed g (depth v) (context v) (bound s) (Succ q) (ext E x) Zero x A).
Proof.
 pose proof (ArithmeticFusedCapturedNumerics.worker_conditions G s v st) as mk.
 assert (replay:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s) (K s)
   (bound s) (arity v) (domain v) (depth v) (env v))) by (field st).
 pose proof (ArithmeticFusedClosureBudget.step G (bound s) q E x credit base bx) as sizes.
 pose proof (ArithmeticFusedAtomicAppendBudget.lookups G (physical s) (K s) (bound s) (and_left _ _ _ replay)) as head.
 apply and_intro;[exact (and_left _ _ _ sizes)|apply and_intro;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|]].
 apply and_intro;[exact bx|apply and_intro].
 - eapply ArithmeticHereditaryConstructors.get_zero;[exact (worker_model _ _ mk)|].
   eapply ArithmeticFusedMixedTelescope.get_room;[exact head|exact (and_right _ _ _ sizes)|apply zero|].
   eapply transitive;[exact bx|apply ArithmeticFusedClosureEnvironment.value_bound].
 - apply and_intro;[exact (ArithmeticFusedPrepaidArgument.selected G O s v h seed g f B t T x A mk subj class pair)|].
   apply and_intro;[exact (ArithmeticFusedPrepaidSlotScope.scopes G O s v h seed g f B t T x A mk subj class pair)|
   exact (ArithmeticFusedTerminalReserve.named G O s v h seed g f B t T x A mk subj class pair)].
Defined.

Definition append G S K0 J p seed g n D m q E i x A z
 (room:derives G (ArithmeticFusedRankOneReplaySyntax.room S K0 m))
 (h:derives G (cell K0 J p seed g n D m q E i x A))
 (credit:derives G (Le (Succ q) m)) (bz:derives G (Le z (size m))):
 derives G (cell K0 J p seed g n D m (Succ q) (ext E z) (Succ i) x A).
Proof.
 pose proof (ArithmeticFusedClosureBudget.step G m q E z credit (and_left _ _ _ h) bz) as sizes.
 assert (idx:derives G (Le (Succ i) q)) by (field h).
 assert (mk:derives G (conditions K0)) by (field room).
 pose proof (ArithmeticFusedAtomicAppendBudget.lookups G S K0 m room) as head.
 apply and_intro;[exact (and_left _ _ _ sizes)|apply and_intro;[apply ArithmeticSuccessorDeductions.successor_monotone,idx|]].
 apply and_intro;[field h|apply and_intro].
 - eapply ArithmeticHereditaryConstructors.get_successor;[exact (worker_model _ _ mk)|field h|].
   eapply ArithmeticFusedMixedTelescope.get_room;[exact head|exact (and_right _ _ _ sizes)| |].
   + eapply transitive;[exact idx|]. eapply transitive;[apply successor_right,reflexive|].
     eapply transitive;[exact credit|apply ArithmeticFusedAtomicAppendBudget.original].
   + eapply transitive;[|apply ArithmeticFusedClosureEnvironment.value_bound];field h.
 - field h.
Defined.

Definition read G K0 J p seed g n D m q E i x A y
 (model:derives G (conditions K0)) (h:derives G (cell K0 J p seed g n D m q E i x A))
 (picked:derives G (get K0 E i y)):
 derives G (And (Eq x y) (And (typing J n D y A) (valid p seed g n D y A))).
Proof.
 pose proof (ArithmeticEnvironmentLookupFunctionality.lookup_unique G _ _ _ _ E i x y
   (worker_model _ _ model) ltac:(field h) picked) as same.
 apply and_intro;[exact same|apply and_intro].
 - assert (ty:derives G (typing J n D x A)) by (field h).
   eapply ArithmeticFactTransport.transport;[|exact ty].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact same|split;[apply eq_reflexivity|exact tt]]]].
 - eapply (ArithmeticFusedResidualVariable.move_root _ p seed g n D x A);[apply eq_reflexivity|exact same|apply eq_reflexivity|field h].
Defined.

(** Consume the certificate of the row actually returned by the lookup.
    The insertion and offsets may be selected after all the storage appends. *)
Definition cross G K0 J Q root e price seed g n D m q E i x A y I H z B
 (model:derives G (conditions K0))
 (held:derives G (cell K0 J (W.Parameters Q root (Succ e) price) seed g n D m q E i x A))
 (picked:derives G (get K0 E i y))
 (edge:derives G (W.world (W.Parameters Q root (Succ e) price) one I n D Zero H))
 (child:derives G (ArithmeticFusedGradedLookup.state Q seed g (Add n one) H))
 (subject:derives G (off Q Zero one y z)) (classifier:derives G (off Q Zero one A B)):
 derives G (And (typing (ArithmeticFusedFutureEntry.readout Q) (Add n one) H z B)
 (valid (W.Parameters Q root e price) seed g (Add n one) H z B)).
Proof.
 pose proof (read G K0 J _ seed g n D m q E i x A y model held picked) as found.
 eapply ArithmeticFusedCapturedSlotEdge.step;[exact (and_right _ _ _ (and_right _ _ _ found))|
 exact edge|exact child|exact subject|exact classifier|apply reflexive|].
 eapply left_equality;[apply symmetry,ArithmeticFusedTerminalProductLift.successor_cost|apply reflexive].
Defined.
End ArithmeticFusedPrepaidOlder.
Print Assumptions ArithmeticFusedPrepaidOlder.capture.
Print Assumptions ArithmeticFusedPrepaidOlder.append.
Print Assumptions ArithmeticFusedPrepaidOlder.cross.
