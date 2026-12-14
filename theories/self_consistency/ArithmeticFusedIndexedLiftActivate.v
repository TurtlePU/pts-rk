(** A selected syntactic binder with one paid unit initializes its induction
    state and every stored declaration. No insertion table is an input. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal ArithmeticTypedEnvironmentSyntax
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticLiftedEnvironmentSyntax ArithmeticFixedOriginInterpretation
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticFusedFutureEntry ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedGradedLookup ArithmeticFusedFramedNormal ArithmeticFusedPrepaidBinderWorld ArithmeticFusedIndexedLiftWorld
 ArithmeticFusedIndexedLiftFrame ArithmeticFusedIndexedSlots ArithmeticFusedIndexedFormationFrozen ArithmeticFusedZeroFrameSyntax
 ArithmeticFusedZeroFrameActions ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameLift ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedIndexedLiftActivate.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module F:=ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax.
Module R:=ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves.
Module B:=ArithmeticFusedZeroFrameBounds.ArithmeticFusedZeroFrameBounds.
Module L:=ArithmeticFusedZeroFrameLift.ArithmeticFusedZeroFrameLift.
Module X:=ArithmeticFusedIndexedSlots.ArithmeticFusedIndexedSlots.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module G0:=ArithmeticFusedGradedLookup.ArithmeticFusedGradedLookup.
Local Abbreviation one:=(Succ Zero). Local Abbreviation ext:=(binary GExtend). Local Abbreviation lift:=ArithmeticLiftedEnvironmentSyntax.lifted.
Local Abbreviation rn:=shift_term. Local Abbreviation fixed:=ArithmeticFixedOriginInterpretation.seed.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Definition initial_depth G F0 (v:nat->term) k C r (hs:derives G (F.state F0 v k C)) (br:derives G (Le r (F.target_scope F0))):
 derives G (Le r (v 12)).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (B.prefixes _ _ _ _ _ hs))) as en.
 eapply right_equality;[apply symmetry;exact en|eapply transitive;[exact br|apply ArithmeticAdditionCancellation.extend_right]].
Defined.
Definition child G F0 (v z:nat->term) q root h pr e seed g top k C decl X0 a i
 (n:=v 12) (D:=v 13) (E:=v 14) (P:=W.Parameters q root h pr) (dst:=ext D X0)
 (size:syntax_bound (F.destination F0)=Q.out_bound q) (table:syntax_table (F.destination F0)=Q.out_original q)
 (shared:fixed (F.target_prefix F0)=fixed q)
 (mq:derives G (ArithmeticTypingOffsetSetup.conditions q)) (ready:R.ready G F0) (hs:derives G (F.state F0 v k C))
 (ch:derives G (L.at_child F0 z k C decl n D E X0))
 (normal_room:derives G (And (Le (syntax_bound (F.terminal F0)) (Q.src_bound q)) (Le (normal_bound (F.terminal F0)) (Q.src_bound q))))
 (slots:derives G (X.slots (F.origin F0) (F.terminal F0) P seed top k C n D E))
 (look:derives G (G0.state q seed g n D)) (scope_room:derives G (G0.room q seed g)) (world_room:derives G (W.room P))
 (span:derives G (Le h (Q.amount q))) (root_ok:derives G (Le root (F.target_scope F0))) (cost:derives G (Le (Add one e) h))
 (grade_ok:derives G (Le (Succ g) top)) (small:derives G (Le X0 seed))
 (dom:derives G (replaced (F.terminal F0) Zero n E decl X0))
 (formed:derives G (typing (ArithmeticFusedFutureEntry.readout q) n D X0 (unary TSort a)))
 (num:derives G (ArithmeticCheckerFacts.fact (syntax_table (F.origin F0)) (Succ (syntax_bound (F.origin F0))) Natural [a;i])):
 derives G (And (G0.state q seed (Succ g) (Succ n) dst)
 (X.slots (F.origin F0) (F.terminal F0) (W.Parameters q root e pr) seed top (Succ k) (ext C decl) (Succ n) dst (lift (z 12)))).
Proof.
 pose proof (ArithmeticFusedIndexedFormationFrozen.from_frame G F0 v k C ready hs) as old.
 pose proof (ArithmeticHereditaryNormal.replace_normal _ _ _ _ _ _ _ (ready R.terminal_model) dom (and_left _ _ _ (and_right _ _ _ old))) as normal_X.
 pose proof (ArithmeticFusedFramedNormal.relative_normal G (F.terminal F0) q n X0 normal_room (ready R.terminal_model) mq normal_X) as nx.
 pose proof (ArithmeticFusedIndexedLiftWorld.state G q seed g top n D X0 mq scope_room small grade_ok look nx) as grades.
 apply and_intro;[exact (and_left _ _ _ grades)|].
 assert (active:derives G (Le one h)) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact cost]).
 assert (xt:derives G (Le dst (fixed q))).
 { rewrite <-shared;eapply transitive;[exact (B.target_context_bound G F0 (L.child z n D X0) (Succ k) (ext C decl) (and_left _ _ _ ch))|exact (ready R.offset_target_seed)]. }
 assert (av:derives G (ArithmeticCheckerFacts.fact (Q.out_original q) (Succ (Q.out_bound q)) Natural [a;i])).
 { rewrite <-size,<-table;eapply ArithmeticModelCarrier.original_fact;[eapply transitive;[exact (ready R.source_syntax)|exact (ready R.terminal_syntax)]|
   exact (original_model _ _ (ready R.origin_model))|exact (original_model _ _ (ready R.destination_model))|exact num]. }
 pose proof (ArithmeticFusedIndexedLiftWorld.select G P n D X0 a i seed g mq span (initial_depth _ _ _ _ _ _ hs root_ok)
    world_room active xt look nx formed av) as found.
 unfold ArithmeticFusedPrepaidBinderWorld.selected in found;eapply (eliminate 1);[|exact found];unfold raise.
 rewrite X.slots_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename.
 match goal with |-derives ?H _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 1 _ G _ : move G H (fun j:nat=>1+j)) end.
 pose proof (mv _ mq) as mq2;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mq2.
 pose proof (mv _ hs) as frame2;rewrite ArithmeticFusedZeroFrameActions.state_ren in frame2.
 pose proof (mv _ ch) as child2;rewrite L.at_rename in child2.
 pose proof (mv _ slots) as ss;rewrite X.slots_ren in ss.
 pose proof (mv _ (and_right _ _ _ grades)) as lg;rewrite G0.state_ren,ArithmeticBinaryConstructors.binary_rename in lg.
 unfold dst;rewrite ?ArithmeticBinaryConstructors.binary_rename.
 eapply (ArithmeticFusedIndexedLiftFrame.child _ (F.rename_family S F0) (fun j=>rn (v j)) (fun j=>rn (z j))
  (Q.rename_parameters S q) (rn root) (rn h) (rn pr) (rn e) (rn seed) (rn top) (rn k) (rn C) (rn decl) (rn X0) (Var 0));
 [| |exact mq2|exact (ArithmeticFusedZeroFrameWitnesses.ready_at _ _ _ mv F0 ready)|exact frame2|exact child2|
 exact (mv _ normal_room)|exact ss|apply here|exact lg|exact (mv _ cost)].
 - change (rn (syntax_bound (F.destination F0))=rn (Q.out_bound q));rewrite size;reflexivity.
 - change (rn (syntax_table (F.destination F0))=rn (Q.out_original q));rewrite table;reflexivity.
Defined.
End ArithmeticFusedIndexedLiftActivate.
Print Assumptions ArithmeticFusedIndexedLiftActivate.child.
