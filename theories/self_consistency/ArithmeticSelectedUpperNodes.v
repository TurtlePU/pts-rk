(** A free selected occurrence is displaced uniformly in both children. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticSuccessorDeductions ArithmeticFactTransport ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticOffsetShiftNodeView ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampShiftFrame ArithmeticRankedSubstitutionNodeData ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticSelectedStampProgram ArithmeticSelectedStampCases ArithmeticSelectedGapSyntax ArithmeticSelectedGapStorage ArithmeticSelectedGapFrame ArithmeticSelectedShiftRows ArithmeticSelectedStampViews ArithmeticSelectedUpperSyntax ArithmeticSelectedUpperFrame ArithmeticSelectedLowerFrame.
Module ArithmeticSelectedUpperNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSelectedUpperSyntax.ArithmeticSelectedUpperSyntax ArithmeticSelectedUpperFrame.ArithmeticSelectedUpperFrame.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation fs:=(nat->term).
Local Abbreviation target:=ArithmeticSelectedGapFrame.target.
Local Abbreviation offset:=ArithmeticSelectedGapSyntax.offset.
Local Abbreviation out:=ArithmeticSelectedGapSyntax.out.
Definition next_low G q i k (A:derives G (Le i k)):derives G (Le (next q i) (next q k)).
Proof. destruct q;first [apply ArithmeticSuccessorDeductions.successor_monotone;exact A|exact A]. Defined.
Theorem combine G p binding bit s k i u a b (F:state G p (shape binding bit) s)
 (H:derives G (input p (s 1) (source (shape binding bit) s) (stamp (shape binding bit) s) k i u))
 (E:derives G (Eq u (binary (tag(node(shape binding bit))) a b))) (L:derives G (offset p k (s 2) a)) (R:derives G (offset p (next (node(shape binding bit)) k) (s 3) b)):derives G (target p (shape binding bit) s (Add i (p 7)) u).
Proof.
 set (r:=shape binding bit);set (q:=node r);fold r q in F,H,E,R|-*.
 pose proof (and_left _ _ _ H) as lo;pose proof (and_left _ _ _ (and_right _ _ _ H)) as vis;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H))) as prior.
 assert (children:derives G (And (before p (s 1) i (s 2) (s 4)) (before p (next q (s 1)) (next q i) (s 3) (s 5)))).
 { unfold r,q;destruct binding,bit;first [eapply (ArithmeticSelectedStampViews.binder _ _ _ _ _ _ _ _ _ _ _ _ _ _ true);[exact (ArithmeticSelectedLowerFrame.before_model (graphs F))|exact prior]|eapply (ArithmeticSelectedStampViews.binder _ _ _ _ _ _ _ _ _ _ _ _ _ _ false);[exact (ArithmeticSelectedLowerFrame.before_model (graphs F))|exact prior]|eapply ArithmeticSelectedStampViews.application;[exact (ArithmeticSelectedLowerFrame.before_model (graphs F))|exact prior]]. }
 assert (li:derives G (input p (s 1) (s 2) (s 4) k i a)) by (apply and_intro;[exact lo|apply and_intro;[exact vis|apply and_intro;[eapply and_left;exact children|exact L]]]).
 assert (ri:derives G (input p (next q (s 1)) (s 3) (s 5) (next q k) (next q i) b)) by (apply and_intro;[apply next_low;exact lo|apply and_intro;[apply next_low;exact vis|apply and_intro;[eapply and_right;exact children|exact R]]]).
 assert (lc:derives G (out p (s 1) (Add i (p 7)) a (s 4))).
 { eapply (use G p (s 0) _ _ _ (s 6) (first_flag r s));[unfold r;destruct binding,bit;exact (fst (mapped F))|exact li]. }
 assert (rc:derives G (out p (next q (s 1)) (Add (next q i) (p 7)) b (s 5))).
 { eapply (use G p (s 0) _ _ _ (s 7) (second_flag r s));[unfold q,r;destruct binding,bit;exact (snd (mapped F))|exact ri]. }
 eapply (ArithmeticSelectedShiftRows.node_row G p binding bit s k (Add i (p 7)) u a b (row F) (request G p r s k i u F H) E L R lc).
 assert (eqi:derives G (Eq (Add (next q i) (p 7)) (next q (Add i (p 7))))) by (destruct q;first [apply ArithmeticSuccessorDeductions.left_successor|apply eq_reflexivity]).
 eapply ArithmeticFactTransport.transport;[|exact rc];repeat split;first [apply eq_reflexivity|exact eqi|exact tt].
Qed.
Theorem run G p binding bit s k i u (F:state G p (shape binding bit) s) (H:derives G (input p (s 1) (source (shape binding bit) s) (stamp (shape binding bit) s) k i u)):derives G (target p (shape binding bit) s (Add i (p 7)) u).
Proof.
 set (r:=shape binding bit);set (q:=node r);fold r q in F,H|-*.
 assert (O:derives G (offset p k (binary (tag q) (s 2) (s 3)) u)) by (unfold q,r;destruct binding,bit;exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H)))).
 pose proof (ArithmeticOffsetShiftNodeView.node_view G q (p 4) (p 5) (Succ(p 4)) (p 6) k (p 7) (s 2) (s 3) u (ArithmeticSelectedGapStorage.shifted (ArithmeticSelectedLowerFrame.destination (graphs F))) O) as obs.
 eapply (eliminate 2 (p 4));[|exact obs];unfold raise;rewrite ArithmeticSelectedGapFrame.target_rename.
 match goal with |-derives (?D::?J) _=>pose (mv:=ArithmeticSourceModelWitnesses.under_block 2 G (p 4) D);pose proof (here J D) as data end.
 pose (f:=fun j=>2+j);pose proof (mv _ H) as h;rewrite input_rename,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in h.
 eapply (combine _ (ren f p) binding bit (ren f s) _ _ _ (Var 1) (Var 0) (move _ _ _ _ _ _ mv F) h (and_left _ _ _ data) (and_left _ _ _ (and_right _ _ _ data)) (and_right _ _ _ (and_right _ _ _ data))).
Qed.
End ArithmeticSelectedUpperNodes.
Print Assumptions ArithmeticSelectedUpperNodes.run.
