(** Propagate the displaced interval into both children, increasing its
    cutoff and selected index together under a binder. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticSuccessorDeductions ArithmeticFactTransport ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticOffsetShiftNodeView ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampShiftFrame ArithmeticRankedSubstitutionNodeData ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticSelectedStampProgram ArithmeticSelectedStampCases ArithmeticSelectedGapSyntax ArithmeticSelectedGapStorage ArithmeticSelectedGapFrame ArithmeticSelectedShiftRows ArithmeticSelectedGapLeaves.
Module ArithmeticSelectedGapNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSelectedGapSyntax.ArithmeticSelectedGapSyntax ArithmeticSelectedGapStorage.ArithmeticSelectedGapStorage ArithmeticSelectedGapFrame.ArithmeticSelectedGapFrame.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation fs:=(nat->term).
Definition next_lo G q k i (A:derives G (Le k i)):derives G (Le (next q k) (next q i)).
Proof. destruct q;first [apply ArithmeticSuccessorDeductions.successor_monotone;exact A|exact A]. Defined.
Definition next_hi G q k i d (A:derives G (Le (Succ i) (Add k d))):derives G (Le (Succ(next q i)) (Add (next q k) d)).
Proof. destruct q;first [eapply right_equality;[apply symmetry,ArithmeticSuccessorDeductions.left_successor|apply ArithmeticSuccessorDeductions.successor_monotone;exact A]|exact A]. Defined.
Theorem combine G p binding bit s k i u a b (F:state G p (shape binding bit) s) (H:derives G (input p k i (source (shape binding bit) s) u))
 (E:derives G (Eq u (binary (tag(node(shape binding bit))) a b))) (L:derives G (offset p k (s 2) a)) (R:derives G (offset p (next (node(shape binding bit)) k) (s 3) b)):derives G (target p (shape binding bit) s i u).
Proof.
 set (r:=shape binding bit);set (q:=node r);fold r q in F,H,E,R|-*.
 pose proof (and_left _ _ _ H) as lo;pose proof (and_left _ _ _ (and_right _ _ _ H)) as hi.
 assert (li:derives G (input p k i (s 2) a)) by (apply and_intro;[exact lo|apply and_intro;assumption]).
 assert (ri:derives G (input p (next q k) (next q i) (s 3) b)) by (apply and_intro;[apply next_lo;exact lo|apply and_intro;[apply next_hi;exact hi|exact R]]).
 assert (lc:derives G (out p (s 1) i a (s 4))).
 { eapply (use G p (s 0) _ _ _ (s 6) (first_flag r s));[unfold r;destruct binding,bit;exact (fst (mapped F))|exact li]. }
 assert (rc:derives G (out p (next q (s 1)) (next q i) b (s 5))).
 { eapply (use G p (s 0) _ _ _ (s 7) (second_flag r s));[unfold q,r;destruct binding,bit;exact (snd (mapped F))|exact ri]. }
 exact (ArithmeticSelectedShiftRows.node_row G p binding bit s k i u a b (ArithmeticSelectedGapLeaves.row _ _ _ _ F) (ArithmeticSelectedGapLeaves.request _ _ r s _ _ _ H) E L R lc rc).
Qed.
Theorem run G p binding bit s k i u (F:state G p (shape binding bit) s) (H:derives G (input p k i (source (shape binding bit) s) u)):derives G (target p (shape binding bit) s i u).
Proof.
 set (r:=shape binding bit);set (q:=node r);fold r q in F,H|-*.
 assert (O:derives G (offset p k (binary (tag q) (s 2) (s 3)) u)) by (unfold q,r;destruct binding,bit;exact (and_right _ _ _ (and_right _ _ _ H))).
 pose proof (ArithmeticOffsetShiftNodeView.node_view G q (p 4) (p 5) (Succ(p 4)) (p 6) k (p 7) (s 2) (s 3) u (shifted (graphs F)) O) as obs.
 eapply (eliminate 2 (p 4));[|exact obs];unfold raise;rewrite target_rename.
 match goal with |-derives (?D::?J) _=>pose (mv:=ArithmeticSourceModelWitnesses.under_block 2 G (p 4) D);pose proof (here J D) as data end.
 pose (f:=fun j=>2+j);pose proof (mv _ H) as h;rewrite input_rename,ArithmeticRankStampShiftFrame.source_rename in h.
 eapply (combine _ (ren f p) binding bit (ren f s) _ _ _ (Var 1) (Var 0) (move _ _ _ _ _ _ mv F) h (and_left _ _ _ data) (and_left _ _ _ (and_right _ _ _ data)) (and_right _ _ _ (and_right _ _ _ data))).
Qed.
End ArithmeticSelectedGapNodes.
Print Assumptions ArithmeticSelectedGapNodes.run.
