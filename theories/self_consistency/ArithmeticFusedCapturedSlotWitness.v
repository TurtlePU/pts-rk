(** A captured variable body at a paid inner insertion. The rank-zero
    worker produces the two old values; the offset model constructs the
    two new values. No worker run in the new context is a premise. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticBoundedBlockMapping
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin ArithmeticOffsetSubstitutionWitnesses
 ArithmeticOffsetSubstitutionSyntax ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext
 ArithmeticFusedClosureEnvironment ArithmeticFusedCapturedMemory ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureEntry ArithmeticFusedGradedLookup
 ArithmeticFusedResidualObservation ArithmeticFusedInsertionPaths ArithmeticFusedScopedPaths
 ArithmeticFusedCapturedSlots ArithmeticFusedCapturedSlotEdge ArithmeticFusedCapturedOutputOffsets
 ArithmeticFusedEnvironmentWidth ArithmeticWorkerConstructionSetup.
Module ArithmeticFusedCapturedSlotWitness.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module V:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Module O:=ArithmeticOffsetSubstitutionWitnesses.ArithmeticOffsetSubstitutionWitnesses.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation wp:=W.Parameters.
Local Abbreviation valid H seed g n D u A:=(V.validity H seed g (node Zero n D u A)).
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation one P:=(O.one (Q.substitutions P)).
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation K0 s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation box:=Q.offset_bound.

Definition offsets P k d u A x B:=And (off P k d u x) (off P k d A B).
Definition pair P k d u A:=exists_block 2 (box P) (offsets (Q.up_parameters 2 P)
 (up 2 k) (up 2 d) (up 2 u) (up 2 A) (Var 1) (Var 0)).
Lemma offsets_ren P k d u A x B f:rename_formula f (offsets P k d u A x B)=offsets (Q.rename_parameters f P)
 (rn f k) (rn f d) (rn f u) (rn f A) (rn f x) (rn f B).
Proof. unfold offsets;cbn [rename_formula];rewrite !ArithmeticTypingOffsetOrigin.offset_rename;reflexivity. Qed.
Lemma offsets_sub P k d u A x B f:subst_formula f (offsets P k d u A x B)=offsets (Q.subst_parameters f P)
 (sb f k) (sb f d) (sb f u) (sb f A) (sb f x) (sb f B).
Proof. unfold offsets;cbn [subst_formula];rewrite !ArithmeticTypingOffsetOrigin.offset_subst;reflexivity. Qed.
Lemma pair_ren P k d u A f:rename_formula f (pair P k d u A)=pair (Q.rename_parameters f P)
 (rn f k) (rn f d) (rn f u) (rn f A).
Proof. unfold pair;rewrite ArithmeticBoundedClauseSyntax.block_rename,offsets_ren,Q.up_parameters_rename,
 !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition pack G P k d u A x B (sx:derives G (off P k d u x)) (sb0:derives G (off P k d A B)):
 derives G (pair P k d u A).
Proof.
 unfold pair;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>B|_=>x end)).
 - intros [|[|i]] hi;try lia;first [exact (ArithmeticOffsetSubstitutionSyntax.field _ _ k d A B 3 sb0)|
   exact (ArithmeticOffsetSubstitutionSyntax.field _ _ k d u x 3 sx)].
 - rewrite offsets_sub,Q.parameters_assign,!ArithmeticLocalAssignments.assign_up;apply and_intro;assumption.
Defined.
Definition finish G P k d u A x (sx:derives G (off P k d u x)) (b:derives G (one P k d A)):
 derives G (pair P k d u A).
Proof.
 pose proof (renaming _ _ Datatypes.S sx) as xx;rewrite ArithmeticTypingOffsetOrigin.offset_rename in xx.
 eapply ex_elim;[exact b|]. unfold shift_formula;rewrite pair_ren;eapply (pack _ _ _ _ _ _ (shift_term x) (Var 0));[apply under;exact xx|eapply and_right;apply here].
Defined.
Definition choose G P k d u A (choices:derives G (And (one P k d u) (one P k d A))):
 derives G (pair P k d u A).
Proof.
 pose proof (renaming _ _ Datatypes.S (and_right _ _ _ choices)) as bb;rewrite O.one_rename in bb.
 eapply ex_elim;[exact (and_left _ _ _ choices)|]. unfold shift_formula;rewrite pair_ren;eapply (finish _ _ _ _ _ _ (Var 0));
 [eapply and_right;apply here|apply under;exact bb].
Defined.

Definition observed P root e price seed g n X k d u A x B:=And (offsets P k d u A x B)
 (And (ty (ArithmeticFusedFutureEntry.readout P) n X x B)
 (valid (wp P root e price) seed g n X x B)).
Definition result P root e price seed g n X k d u A:=exists_block 2 (box P)
 (observed (Q.up_parameters 2 P) (up 2 root) (up 2 e) (up 2 price) (up 2 seed) (up 2 g)
   (up 2 n) (up 2 X) (up 2 k) (up 2 d) (up 2 u) (up 2 A) (Var 1) (Var 0)).

Definition realize G P r h m seed g n D u A d I k X r' e
 (old:derives G (valid (wp P r h m) seed g n D u A))
 (world:derives G (W.world (wp P r h m) d I n D k X))
 (lookup:derives G (ArithmeticFusedGradedLookup.state P seed g (Add n d) X))
 (base:derives G (Le r r')) (paid:derives G (Le (Add d e) h)) (choices:derives G (pair P k d u A)):
 derives G (result P r' e m seed g (Add n d) X k d u A).
Proof.
 pose (L:=box P).
 pose proof (push 2 L G _ old) as oo;unfold raise in oo;rewrite V.validity_ren,ArithmeticFusedInsertionPaths.node_ren in oo.
 pose proof (push 2 L G _ world) as ww;unfold raise in ww;rewrite W.world_ren in ww.
 pose proof (push 2 L G _ lookup) as ll;unfold raise in ll;rewrite ArithmeticFusedGradedLookup.state_ren in ll.
 unfold result;eapply (ArithmeticBoundedBlockMapping.map_block 2 L);[|exact choices].
 apply and_intro;[apply here|]. eapply (ArithmeticFusedCapturedSlotEdge.step _ (Q.up_parameters 2 P) (up 2 r) (up 2 h)
   (up 2 m) (up 2 seed) (up 2 g) (up 2 n) (up 2 D) (up 2 u) (up 2 A) (up 2 d) (up 2 I) (up 2 k) (up 2 X)).
 - apply under;exact oo.
 - apply under;exact ww.
 - apply under;exact ll.
 - eapply and_left;apply here.
 - eapply and_right;apply here.
 - apply under;exact (push 2 L G _ base).
 - apply under;exact (push 2 L G _ paid).
Defined.

Definition body G s v w z (ready:R.ready G s v w z) seed g O P Q0 m q clock a C E j B b r y V0 d I k X r' e
 (env:derives G (ArithmeticFusedClosureEnvironment.enveloped O P Q0 (K0 s) m q a C (depth v) (context v) E))
 (old:derives G (ArithmeticFusedCapturedSlots.slots (K0 s) (interpretation s) (worlds s v) seed g (depth v) (context v) E))
 (got:derives G (ArithmeticFusedCapturedMemory.answer_point O (K0 s) (interpretation s) P Q0 m q clock a C
      (depth v) (context v) E (ArithmeticCheckerProgram.unary TVar j) B b r y V0))
 (world:derives G (W.world (worlds s v) d I (depth v) (context v) k X))
 (lookup:derives G (ArithmeticFusedGradedLookup.state (target s) seed g (Add (depth v) d) X))
 (base:derives G (Le (target_depth v) r')) (paid:derives G (Le (Add d e) (remaining v))):
 derives G (result (target s) r' e (W.price (worlds s v)) seed g (Add (depth v) d) X k d y V0).
Proof.
 eapply (realize G (target s) (target_depth v) (remaining v) (W.price (worlds s v)) seed g (depth v) (context v)
   y V0 d I k X r' e).
 - eapply ArithmeticFusedCapturedSlots.answer;[exact (R.facts ready R.Started)|exact old|exact got].
 - exact world.
 - exact lookup.
 - exact base.
 - exact paid.
 - apply choose;exact (ArithmeticFusedCapturedOutputOffsets.answer _ _ _ _ _ ready O P Q0 m q clock a C
   (depth v) (context v) E _ B b r y V0 d I k X env got world).
Defined.
End ArithmeticFusedCapturedSlotWitness.
Print Assumptions ArithmeticFusedCapturedSlotWitness.body.
