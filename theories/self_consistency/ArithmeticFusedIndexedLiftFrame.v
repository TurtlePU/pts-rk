(** Construct the naturality models around the terminal worker once within the
    deduction. Both environments are projected from the selected frame states. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors
 ArithmeticLiftedEnvironmentSyntax ArithmeticSupportedLiftResult ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions
 ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameLift ArithmeticFusedFutureCompactChoice
 ArithmeticFusedIndexedSlots ArithmeticFusedIndexedFormationFrozen ArithmeticFusedIndexedLiftFrozen ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedGradedLookup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticWorkerConstructionSetup.
Module ArithmeticFusedIndexedLiftFrame.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module F:=ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax.
Module M:=ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves.
Module L:=ArithmeticFusedZeroFrameLift.ArithmeticFusedZeroFrameLift.
Module X:=ArithmeticFusedIndexedSlots.ArithmeticFusedIndexedSlots.
Module R:=ArithmeticFusedIndexedFormationFrozen.ArithmeticFusedIndexedFormationFrozen.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Local Abbreviation ext:=(binary GExtend). Local Abbreviation lift:=ArithmeticLiftedEnvironmentSyntax.lifted.
Local Abbreviation one:=(Succ Zero). Local Abbreviation rn:=rename_term.
Definition child G F0 (v z:nat->term) q root h price e seed g k C0 decl V I
 (n:=v 12) (D:=v 13) (E:=v 14) (dst:=ext D V)
 (size:syntax_bound (F.destination F0)=Q.out_bound q) (table:syntax_table (F.destination F0)=Q.out_original q)
 (mq:derives G (ArithmeticTypingOffsetSetup.conditions q))
 (ready:M.ready G F0) (current:derives G (F.state F0 v k C0))
 (ch:derives G (L.at_child F0 z k C0 decl n D E V))
 (room:derives G (And (Le (syntax_bound (F.terminal F0)) (Q.src_bound q)) (Le (normal_bound (F.terminal F0)) (Q.src_bound q))))
 (ss:derives G (X.slots (F.origin F0) (F.terminal F0) (W.Parameters q root h price) seed g k C0 n D E))
 (we:derives G (W.world (W.Parameters q root h price) one I n D Zero dst))
 (lg:derives G (ArithmeticFusedGradedLookup.state q seed g (Add n one) dst)) (cost:derives G (Le (Add one e) h)):
 derives G (X.slots (F.origin F0) (F.terminal F0) (W.Parameters q root e price) seed g (Succ k) (ext C0 decl) (Succ n) dst (lift (z 12))).
Proof.
 pose proof (R.from_frame G F0 v k C0 ready current) as old.
 pose proof (R.from_frame G F0 (L.child z n D V) (Succ k) (ext C0 decl) ready (and_left _ _ _ ch)) as new.
 change (derives G (R.environment (F.origin F0) (F.classes F0) (F.terminal F0) (F.destination F0) (Succ k)
  (ext C0 decl) (Succ n) dst (lift (z 12)))) in new.
 pose proof (and_right _ _ _ ch) as shifted.
 eapply (ArithmeticFusedFutureCompactChoice.construction G (F.terminal F0) _ (ready M.terminal_model)).
 intros H f mv W0 same cm.
 rewrite X.slots_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename.
 rewrite <-same.
 pose proof (mv _ mq) as qm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in qm.
 pose proof (mv _ (ready M.origin_model)) as om;change (derives H (rename_formula f (conditions (F.origin F0)))) in om;rewrite conditions_rename in om.
 pose proof (mv _ (ready M.destination_model)) as nm;change (derives H (rename_formula f (conditions (F.destination F0)))) in nm;rewrite conditions_rename in nm.
 pose proof (mv _ old) as old2;rewrite R.environment_ren in old2.
 pose proof (mv _ new) as new2;rewrite R.environment_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename in new2.
 pose proof (mv _ ss) as slots;rewrite X.slots_ren in slots.
 pose proof (mv _ shifted) as ff;rewrite ArithmeticSupportedLiftResult.shifted_rename in ff.
 pose proof (mv _ we) as edge;rewrite W.world_ren in edge.
 pose proof (mv _ lg) as lograde;rewrite ArithmeticFusedGradedLookup.state_ren in lograde.
 eapply (ArithmeticFusedIndexedLiftFrozen.all H (rename_parameters f (F.origin F0)) (rename_parameters f (F.classes F0))
   W0 (rename_parameters f (F.destination F0)) (Q.rename_parameters f q) _ _ _ _ _ _ (rn f k) (rn f C0)
   (rn f decl) (rn f n) (rn f D) (rn f E) (rn f I) (rn f dst) (rn f (z 12)));
 [| |exact cm|exact qm|exact om|exact nm|rewrite same;exact (mv _ (ready M.source_syntax))|rewrite same;exact (mv _ room)|
 rewrite same;exact old2|rewrite same;exact new2|rewrite same;exact slots|rewrite same;exact ff|exact edge|exact lograde|exact (mv _ cost)].
 - change (rn f (syntax_bound (F.destination F0))=rn f (Q.out_bound q));rewrite size;reflexivity.
 - change (rn f (syntax_table (F.destination F0))=rn f (Q.out_original q));rewrite table;reflexivity.
Defined.
End ArithmeticFusedIndexedLiftFrame.
Print Assumptions ArithmeticFusedIndexedLiftFrame.child.
