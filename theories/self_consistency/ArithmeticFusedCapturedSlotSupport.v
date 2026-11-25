(** Reinstall an entry after an inner insertion. The residual window pays
    subsequent ordinary prefixes of the shifted term and its actual type.
    Every entry may use the same reamounted insertion table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFiniteSetActions
 ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerConstructionSetup ArithmeticJointApplicationBounds ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetReamount ArithmeticTypingOffsetOrigin ArithmeticPrefixTypingSupport ArithmeticFusedZeroSelection
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureCompactChoice ArithmeticFusedFutureWindow ArithmeticFusedFutureGuardedBinder
 ArithmeticFusedFutureEntry ArithmeticFusedFutureTyping ArithmeticFusedFutureInsertions ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedPrefixes ArithmeticFusedGradedLookup ArithmeticFusedCapturedSlots
 ArithmeticFusedGradedPaths ArithmeticFusedPathClosure ArithmeticFusedInsertionPaths ArithmeticBoundedBlockMapping ArithmeticFusedResidualObservation
 ArithmeticFusedCapturedReturnEdge ArithmeticFusedCapturedSlotEdge ArithmeticFusedEnvironmentWidth.
Module ArithmeticFusedCapturedSlotSupport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation W:=ArithmeticFusedFutureGuardedWorld.Parameters.
Local Abbreviation world:=ArithmeticFusedFutureGuardedWorld.world.
Local Abbreviation priceW:=ArithmeticFusedFutureGuardedWorld.price.
Local Abbreviation physical_world:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation wd:=ArithmeticFusedFutureGuardedPrefixes.window.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation K0 s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation Qcond:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation validity Q seed g n D t A:=(ArithmeticFusedResidualObservation.validity Q seed g (node Zero n D t A)).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].

Definition node_after G Q root reach price n D d I k X u A y B next_root e
 (edge:derives G (world (W Q root reach price) d I n D k X))
 (term_shift:derives G (off Q k d u y)) (type_shift:derives G (off Q k d A B)):
 derives G (Le (node Zero (Add n d) X y B) (ArithmeticFusedInsertionPaths.limit (W Q next_root e price))).
Proof.
 pose (W1:=W Q next_root e price).
 pose proof (and_right _ _ _ edge) as connection.
 assert (cx:forall i,derives G (Le (nth i [n;D;k;X] Zero) (ArithmeticTypingOffsetParameters.context_bound Q))).
 { intro i;apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ Context [n;D;k;X] i ltac:(field connection)). }
 assert (sh:forall t z,derives G (off Q k d t z)->derives G (Le z (ArithmeticTypingOffsetParameters.offset_bound Q))).
 { intros t z found;apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ Shift [k;d;t;z] 3 found). }
 assert (include:forall z,derives G (Le z (ArithmeticFusedFutureInsertions.box Q))->derives G (Le z (ArithmeticFusedInsertionPaths.box W1))).
 { intros z h;eapply transitive;[exact h|apply ArithmeticDigitBounds.extend_left]. }
 eapply ArithmeticFusedInsertionPaths.node_bound;[apply zero| | | |].
 - apply ArithmeticAdditionOrder.monotone;apply include;eapply transitive;
   [exact (cx 0)|unfold ArithmeticFusedFutureInsertions.box;ArithmeticFusedZeroSelection.pick|
    exact (and_left _ _ _ (and_right _ _ _ connection))|unfold ArithmeticFusedFutureInsertions.box;ArithmeticFusedZeroSelection.pick].
 - apply include;eapply transitive;[exact (cx 3)|unfold ArithmeticFusedFutureInsertions.box;ArithmeticFusedZeroSelection.pick].
 - apply include;eapply transitive;[exact (sh u y term_shift)|unfold ArithmeticFusedFutureInsertions.box;ArithmeticFusedZeroSelection.pick].
 - apply include;eapply transitive;[exact (sh A B type_shift)|unfold ArithmeticFusedFutureInsertions.box;ArithmeticFusedZeroSelection.pick].
Defined.

Definition prepared P n D t A:=And (ArithmeticFusedFutureGuardedPrefixes.ready P n D)
 (And (ArithmeticFusedFutureGuardedWorld.all P n D t A)
 (And (Le t (ArithmeticTypingOffsetParameters.src_bound (ArithmeticFusedFutureGuardedWorld.core P)))
 (And (Le A (ArithmeticTypingOffsetParameters.src_bound (ArithmeticFusedFutureGuardedWorld.core P)))
 (And (ArithmeticTypingOffsetOrigin.type_scope (ArithmeticFusedFutureGuardedWorld.core P) n t)
      (ArithmeticTypingOffsetOrigin.type_scope (ArithmeticFusedFutureGuardedWorld.core P) n A))))).
Lemma prepared_ren P n D t A f:rename_formula f (prepared P n D t A)=prepared
 (ArithmeticFusedFutureGuardedWorld.ren f P) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f A).
Proof. unfold prepared;cbn [rename_formula];rewrite ArithmeticFusedFutureGuardedPrefixes.ready_ren,
 ArithmeticFusedFutureGuardedWorld.all_ren,!ArithmeticTypingOffsetOrigin.type_scope_rename;reflexivity. Qed.
Definition install G P n D t A L I (table:derives G (Qcond (wd P I))) (ready:derives G (prepared P n D t A)):
 derives G (ArithmeticPrefixTypingSupport.support (wd P I) L n D Zero n D t A).
Proof.
 eapply ArithmeticPrefixTypingSupport.computed;[exact table|field ready|field ready|field ready|field ready|].
 eapply (ArithmeticFusedFutureGuardedPrefixes.ordinary G P I n D t A);field ready.
Defined.
Local Abbreviation limit P:=(ArithmeticFiniteSetActions.capacity (Succ (ArithmeticTypingOffsetParameters.context_bound (ArithmeticFusedFutureGuardedWorld.core P)))).
Definition chosen P L n D t A:=exists_block 1 (limit P)
 (And (Qcond (wd (ArithmeticFusedFutureGuardedWorld.up0 1 P) (Var 0)))
   (ArithmeticPrefixTypingSupport.support (wd (ArithmeticFusedFutureGuardedWorld.up0 1 P) (Var 0)) (up 1 L)
   (up 1 n) (up 1 D) Zero (up 1 n) (up 1 D) (up 1 t) (up 1 A))).
Definition allocate G P L n D t A (ready:derives G (prepared P n D t A)):
 derives G (chosen P L n D t A).
Proof.
 pose proof (push 1 (limit P) G _ ready) as rr;unfold raise in rr;rewrite prepared_ren in rr.
 pose proof (and_left _ _ _ ready) as base.
 unfold chosen;eapply (ArithmeticBoundedBlockMapping.map_block 1 (limit P));
 [|exact (ArithmeticTypingOffsetReamount.construct G (ArithmeticFusedFutureGuardedWorld.core P)
 (ArithmeticFusedFutureGuardedWorld.reach P) ltac:(field base) ltac:(field base))].
 apply and_intro;[apply here|eapply install;[apply here|apply under;exact rr]].
Defined.
Section Edge.
Variables (G:list formula) (s:setup) (v:frame) (seed g n D d I k X u A y B e:term).
Context (started:derives G (start s v))
 (fund:derives G (ArithmeticFusedFutureCompactChoice.funded (maps s) (worker s) (width s) (duration s)))
 (edge:derives G (world (physical_world s v) d I n D k X))
 (look:derives G (ArithmeticFusedGradedLookup.state (target s) seed g (Add n d) X))
 (term_shift:derives G (off (target s) k d u y)) (type_shift:derives G (off (target s) k d A B))
 (paid:derives G (Le (Add d e) (remaining v))).
Let P:=target s.
Let W1:=W P (target_depth v) e (priceW (physical_world s v)).
Let m:=Add n d.
Definition credit:derives G (Le e (ArithmeticTypingOffsetParameters.amount P)).
Proof.
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|].
 eapply transitive;[exact paid|]. change (derives G (Le (remaining v) (duration s))).
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|field started].
Defined.
Definition ready:derives G (ArithmeticFusedFutureGuardedPrefixes.ready W1 m X).
Proof.
 assert (r:derives G (Le (Add (target_depth v) k) n)) by (field (and_left _ _ _ edge)).
 apply and_intro;[exact (ArithmeticFusedFutureWindow.prefix _ _ _ started)|apply and_intro;[exact credit|]].
 apply and_intro;[|apply and_intro;[field (and_left _ _ _ edge)|field (and_right _ _ _ look)]].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply transitive;[exact r|apply ArithmeticAdditionCancellation.extend_right].
Defined.
Context (r:term) (F t T:term)
 (env_nf:derives G (ArithmeticHereditaryNormalSyntax.environment (K0 s) m F))
 (worker_t:derives G (replaced (K0 s) r m F t y)) (worker_T:derives G (replaced (K0 s) r m F T B)).
Definition prepare (before:derives G (validity (physical_world s v) seed g n D u A)):
 derives G (And (typing (interpretation s) m X y B) (prepared W1 m X y B)).
Proof.
 pose proof (ArithmeticFusedCapturedSlotEdge.step G P (target_depth v) (remaining v) (priceW (physical_world s v))
   seed g n D u A d I k X y B (target_depth v) e before edge look term_shift type_shift (reflexive G (target_depth v)) paid) as stepped.
 apply and_intro;[eapply and_left;exact stepped|apply and_intro;[exact ready|]].
 apply and_intro.
 - apply ArithmeticFusedResidualObservation.at_zero.
   eapply (ArithmeticFusedResidualObservation.observe G W1 seed g (node Zero m X y B) Zero m X y B);
    [eapply and_right;exact stepped|apply ArithmeticFusedPathClosure.identity].
   eapply node_after;[exact edge|exact term_shift|exact type_shift].
 - apply and_intro;[|apply and_intro;[|apply and_intro]].
   + eapply transitive;[exact (ArithmeticJointApplicationBounds.worker_field _ (K0 s) ArithmeticHereditaryProgram.Replace [r;m;F;t;y] 4 worker_t)|apply ArithmeticFusedFutureGuardedBinder.worker_room].
   + eapply transitive;[exact (ArithmeticJointApplicationBounds.worker_field _ (K0 s) ArithmeticHereditaryProgram.Replace [r;m;F;T;B] 4 worker_T)|apply ArithmeticFusedFutureGuardedBinder.worker_room].
   + eapply (ArithmeticFusedCapturedReturnEdge.scope_output G s v started fund r m F t y env_nf worker_t).
   + eapply (ArithmeticFusedCapturedReturnEdge.scope_output G s v started fund r m F T B env_nf worker_T).
Defined.

Definition at_table L J (table:derives G (Qcond (wd W1 J)))
 (before:derives G (validity (physical_world s v) seed g n D u A)):
 derives G (And (typing (interpretation s) m X y B) (ArithmeticPrefixTypingSupport.support (wd W1 J) L m X Zero m X y B)).
Proof. pose proof (prepare before) as h;apply and_intro;[eapply and_left;exact h|
 eapply install;[exact table|eapply and_right;exact h]]. Defined.

Definition slot L E i
 (stored:derives G (ArithmeticFusedCapturedSlots.slots (K0 s) (interpretation s) (physical_world s v) seed g n D E))
 (entry:derives G (get (K0 s) E i u)) (ty:derives G (typing (interpretation s) n D u A)):
 derives G (And (typing (interpretation s) m X y B) (chosen W1 L m X y B)).
Proof.
 pose proof (prepare (ArithmeticFusedCapturedSlots.use G _ _ _ seed g n D E i u A stored entry ty)) as h.
 apply and_intro;[eapply and_left;exact h|eapply allocate;eapply and_right;exact h].
Defined.
End Edge.
End ArithmeticFusedCapturedSlotSupport.
Print Assumptions ArithmeticFusedCapturedSlotSupport.at_table.
Print Assumptions ArithmeticFusedCapturedSlotSupport.slot.
