(** A unit insertion uses a single fresh worker pair for the body and
    its classifier. The captured evaluator supplies that pair as a bounded
    existential. Its ordinary typing point suffices to discharge the
    requested destination judgment. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDigitBounds
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticFactTransport ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedReplacementSyntax ArithmeticWorkerConstructionSetup ArithmeticHereditaryNaturalitySetup
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFutureCompactChoice ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedCapturedMemory ArithmeticFusedClosureEnvironment ArithmeticFusedCapturedPrefix
 ArithmeticFusedCapturedIndexCall ArithmeticFusedCapturedReturnEdge.
Module ArithmeticFusedCapturedReturnReplay.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation N s:=(ArithmeticWorkerConstructionSetup.transport (worker s)).
Local Abbreviation funded s:=(ArithmeticFusedFutureCompactChoice.funded (maps s) (worker s) (width s) (duration s)).
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation possible:=ArithmeticFusedFutureGuardedWorld.possible.
Local Abbreviation mapped:=ArithmeticHereditaryNaturalitySetup.mapped.
Local Abbreviation rep:=ArithmeticTypedEnvironmentSyntax.replaced.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation point s:= (ArithmeticTypedReplacementSyntax.point (interpretation s) (interpretation s)
 (ArithmeticHereditaryNormalSetup.worker_bound (K s)) (ArithmeticHereditaryNormalSetup.worker_table (K s)) Zero).
Local Abbreviation result s L:= (ArithmeticTypedReplacementSyntax.result (interpretation s) (interpretation s) L
 (ArithmeticHereditaryNormalSetup.worker_bound (K s)) (ArithmeticHereditaryNormalSetup.worker_table (K s)) Zero).
Local Abbreviation cap:=ArithmeticFusedCapturedMemory.answer_point.
Local Abbreviation env:=ArithmeticFusedClosureEnvironment.state_index_at.
Local Abbreviation one:=(Succ Zero).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let v:=constr:(and_right _ _ _ h) in field v].

Local Lemma bound_up s : up 2 (ArithmeticHereditaryNormalSetup.worker_bound (K s)) =
 ArithmeticHereditaryNormalSetup.worker_bound (K (move_setup (fun i=>2+i) s)).
Proof. reflexivity. Qed.
Local Lemma table_up s : up 2 (ArithmeticHereditaryNormalSetup.worker_table (K s)) =
 ArithmeticHereditaryNormalSetup.worker_table (K (move_setup (fun i=>2+i) s)).
Proof. reflexivity. Qed.
Definition outputs G s v O S Q m q tick j C0 n D E F k t B b r u V n' X x A I z U
 (started:derives G (start s v)) (money:derives G (funded s))
 (depth_eq:derives G (Eq n' (Add n one)))
 (map:derives G (mapped (N s) k E F)) (before:derives G (env O S Q (K s) m q j C0 n D E))
 (old:derives G (cap O (K s) (interpretation s) S Q m q tick j C0 n D E t B b r u V))
 (chosen:derives G (point s j C0 n' X F t B x A))
 (ask:derives G (possible (worlds s v) n D u V one I k X z U)):
 derives G (ty (interpretation s) (Add n one) X z U).
Proof.
 assert (cut:derives G (Le k n)).
 { eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ ask)))]. }
 assert (ns:derives G (Eq n' (Succ n))).
 { eapply ArithmeticEquality.transitivity;[exact depth_eq|].
   eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply ArithmeticEquality.successor,arithmetic,addition_zero]. }
 pose proof (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ old))) as original.
 assert (enn:derives G (ArithmeticHereditaryNormalSyntax.environment (K s) n E)) by (field (and_left _ _ _ (and_right _ _ _ before))).
 assert (change_depth:forall a y,derives G (rep (K s) Zero n' F a y)->derives G (rep (K s) Zero (Succ n) F a y)).
 { intros a y h;eapply ArithmeticFactTransport.transport;[|exact h].
   split;[apply eq_reflexivity|split;[exact ns|repeat (split;[apply eq_reflexivity|]);exact tt]]. }
 pose proof (ArithmeticFusedCapturedReturnEdge.unit_value G s v started money Zero n k E F t u x z cut enn map
  (and_left _ _ _ original) (change_depth _ _ (and_left _ _ _ chosen)) (and_left _ _ _ (and_right _ _ _ ask))) as term_eq.
 pose proof (ArithmeticFusedCapturedReturnEdge.unit_value G s v started money Zero n k E F B V A U cut enn map
  (and_left _ _ _ (and_right _ _ _ original)) (change_depth _ _ (and_left _ _ _ (and_right _ _ _ chosen)))
  (and_right _ _ _ (and_right _ _ _ ask))) as type_eq.
 eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ chosen)))].
 split;[exact depth_eq|split;[apply eq_reflexivity|split;[exact term_eq|split;[exact type_eq|exact tt]]]].
Defined.

Definition selected G s v O S Q m q tick j C0 n D E F k t B b r u V n' X L I z U
 (started:derives G (start s v)) (money:derives G (funded s))
 (depth_eq:derives G (Eq n' (Add n one)))
 (map:derives G (mapped (N s) k E F)) (before:derives G (env O S Q (K s) m q j C0 n D E))
 (old:derives G (cap O (K s) (interpretation s) S Q m q tick j C0 n D E t B b r u V))
 (values:derives G (result s L j C0 n' X F t B))
 (ask:derives G (possible (worlds s v) n D u V one I k X z U)):
 derives G (ty (interpretation s) (Add n one) X z U).
Proof.
 pose proof (push 2 L G _ started) as st;unfold raise in st;rewrite start_ren in st.
 pose proof (push 2 L G _ money) as fund;unfold raise in fund;rewrite ArithmeticFusedFutureCompactChoice.funded_ren in fund.
 pose proof (push 2 L G _ depth_eq) as dep.
 pose proof (push 2 L G _ map) as mp;unfold raise in mp;rewrite ArithmeticHereditaryNaturalitySetup.mapped_rename in mp.
 pose proof (push 2 L G _ before) as env0;unfold raise in env0;rewrite ArithmeticFusedClosureEnvironment.state_index_at_ren in env0.
 pose proof (push 2 L G _ old) as r0;unfold raise in r0;rewrite ArithmeticFusedCapturedMemory.answer_point_ren,interp_ren in r0.
 pose proof (push 2 L G _ ask) as h;unfold raise in h;rewrite ArithmeticFusedFutureGuardedWorld.possible_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren in h.
 eapply (eliminate 2 L);[|exact values].
 unfold raise;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,interp_ren.
 eapply (outputs _ (move_setup (fun i=>2+i) s) (move_frame (fun i=>2+i) v)
  (ArithmeticHereditaryNormalSetup.up_parameters 2 O) (ArithmeticTypingOffsetParameters.up_parameters 2 S)
  (ArithmeticTypingOffsetParameters.up_parameters 2 Q) (up 2 m) (up 2 q) (up 2 tick) (up 2 j) (up 2 C0) (up 2 n) (up 2 D)
  (up 2 E) (up 2 F) (up 2 k) (up 2 t) (up 2 B) (up 2 b) (up 2 r) (up 2 u) (up 2 V) (up 2 n') (up 2 X) (Var 1) (Var 0) (up 2 I) (up 2 z) (up 2 U)).
 - apply under;exact st.
 - apply under;exact fund.
 - apply under;exact dep.
 - apply under;exact mp.
 - apply under;exact env0.
 - apply under;exact r0.
 - match goal with |-derives (?p::?ctx) ?goal=>
    assert (aligned:p=goal) by (unfold ArithmeticHereditaryNormalSetup.up_parameters;
      rewrite (interp_ren s (fun i=>2+i)),(bound_up s),(table_up s);reflexivity);
    exact (eq_rect p (fun y=>derives (p::ctx) y) (here ctx p) goal aligned) end.
 - apply under;exact h.
Defined.

Definition evaluate G s v next O S Q m q q' tick j C0 n D E F k t B b r u V I z U
 (started:derives G (start s v)) (money:derives G (funded s)) (depth_eq:derives G (Eq (depth next) (Add n one)))
 (map:derives G (mapped (N s) k E F)) (before:derives G (env O S Q (K s) m q j C0 n D E))
 (old:derives G (cap O (K s) (interpretation s) S Q m q tick j C0 n D E t B b r u V))
 (input:derives G (ArithmeticFusedCapturedIndexCall.inputs false Zero O S s next q' j C0 F t B))
 (ask:derives G (possible (worlds s v) n D u V one I k (context next) z U)):
 derives G (ty (interpretation s) (Add n one) (context next) z U).
Proof.
 pose proof (ArithmeticFusedCapturedIndexCall.total_for false Zero G O S s next q' j C0 F t B input) as out.
 eapply selected;[exact started|exact money|exact depth_eq|exact map|exact before|exact old|exact out|exact ask].
Defined.
End ArithmeticFusedCapturedReturnReplay.
Print Assumptions ArithmeticFusedCapturedReturnReplay.evaluate.
