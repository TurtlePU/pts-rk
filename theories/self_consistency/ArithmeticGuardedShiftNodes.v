(** The body of each shifted binder inherits its genuine selected grade at
    index zero. The shift cutoff for that body is a successor. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticSuccessorDeductions ArithmeticFactTransport ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticOffsetShiftNodeView ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampShiftFrame ArithmeticRankedSubstitutionNodeData ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticSelectedStampProgram ArithmeticSelectedStampCases ArithmeticSelectedGapSyntax ArithmeticSelectedGapStorage ArithmeticSelectedGapFrame ArithmeticSelectedShiftRows ArithmeticSelectedStampViews ArithmeticSelectedLowerSyntax ArithmeticSelectedLowerFrame ArithmeticSelectedLower ArithmeticGuardedStampProgram ArithmeticGuardedStampConstructors ArithmeticGuardedStampViews ArithmeticGuardedShiftSyntax ArithmeticGuardedShiftStorage ArithmeticGuardedShiftFrame.
Module ArithmeticGuardedShiftNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticGuardedShiftSyntax.ArithmeticGuardedShiftSyntax ArithmeticGuardedShiftStorage.ArithmeticGuardedShiftStorage ArithmeticGuardedShiftFrame.ArithmeticGuardedShiftFrame.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation fs:=(nat->term).
Local Abbreviation offset:=ArithmeticSelectedGapSyntax.offset.
Local Abbreviation gi:=ArithmeticRankedRedexCases.grade.
Local Abbreviation setgrade:=ArithmeticGuardedShiftStorage.grade.
Local Abbreviation priced p:=(setgrade p (p 0)).
Definition kind (binding bit:bool):=if binding then ArithmeticGuardedStampProgram.Binder bit else ArithmeticGuardedStampProgram.ApplyNode.
Definition slots (p s:fs) binding bit a b (i:nat):=match i with 0=>Add (s 1) (p 7)|3=>a|4=>b|5=>s 4|6=>s 5|7=>gi (shape binding bit) s|8=>s 10|_=>Zero end.
Definition selected_body G p bit s k b (F:state G p (Binder bit) s)
 (sel:derives G (ArithmeticSelectedStampProgram.selected (p 12) (p 11) (Succ(s 1)) Zero (s 3) (s 5) (s 10)))
 (R:derives G (offset p (Succ k) (s 3) b)):
 derives G (ArithmeticSelectedStampProgram.selected (p 10) (p 9) (Succ(Add (s 1) (p 7))) Zero b (s 5) (s 10)).
Proof.
 pose (q:=setgrade p (s 10));pose (T:=graphs F);pose proof (locals F 10 ltac:(destruct bit;cbn;lia)) as gb.
 assert (body:derives G (entry q (s 0) (Succ(s 1)) (s 3) (s 5) (s 7) (s 9))) by (destruct bit;exact (snd (premises F))).
 assert (sel':derives G (ArithmeticSelectedLowerSyntax.input q (Succ(s 1)) (s 3) (s 5) (Succ k) Zero b)).
 { apply and_intro;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|apply and_intro;assumption]. }
 pose proof (ArithmeticSelectedLower.prove G q (s 0) (Succ(s 1)) (s 3) (s 5) (s 7) (s 9) (Succ k) Zero b (ranking T) (lower _ _ _ T gb) body sel') as S.
 eapply ArithmeticFactTransport.transport;[|exact S];repeat split;first [apply ArithmeticSuccessorDeductions.left_successor|apply eq_reflexivity|exact tt].
Defined.
Theorem combine G p binding bit s k u a b (F:state G p (shape binding bit) s) (H:derives G (input p (s 1) (source (shape binding bit) s) (stamp (shape binding bit) s) k u))
 (E:derives G (Eq u (binary (tag(node(shape binding bit))) a b))) (L:derives G (offset p k (s 2) a)) (R:derives G (offset p (next (node(shape binding bit)) k) (s 3) b)):derives G (target p (shape binding bit) s u).
Proof.
 set (r:=shape binding bit);set (q:=node r);fold r q in F,H,E,R|-*;pose proof (and_left _ _ _ H) as old.
 assert (views:derives G (And (before p (s 1) (s 2) (s 4)) (And (before p (next q (s 1)) (s 3) (s 5)) (if binding then ArithmeticSelectedStampProgram.selected (p 12) (p 11) (Succ(s 1)) Zero (s 3) (s 5) (s 10) else Eq Zero Zero)))).
 { unfold q,r;destruct binding,bit;first [eapply (ArithmeticGuardedStampViews.binder _ _ _ _ _ _ _ _ _ _ _ true);[exact (source_model (graphs F))|exact old]|eapply (ArithmeticGuardedStampViews.binder _ _ _ _ _ _ _ _ _ _ _ false);[exact (source_model (graphs F))|exact old]|pose proof (ArithmeticGuardedStampViews.application G (p 11) (p 12) (p 15) (s 1) (s 2) (s 3) (s 4) (s 5) (s 10) (source_model (graphs F)) old) as v;apply and_intro;[exact (and_left _ _ _ v)|apply and_intro;[exact (and_right _ _ _ v)|apply eq_reflexivity]]]. }
 assert (lc:derives G (out p (s 1) a (s 4))).
 { eapply (use G p (s 0) _ _ _ (s 6) (first_flag r s) k a);[unfold r;destruct binding,bit;exact (fst (mapped F))|apply and_intro;[eapply and_left;exact views|exact L]]. }
 assert (rc:derives G (out p (next q (s 1)) b (s 5))).
 { eapply (use G p (s 0) _ _ _ (s 7) (second_flag r s) (next q k) b);[unfold q,r;destruct binding,bit;exact (snd (mapped F))|apply and_intro;[eapply and_left;eapply and_right;exact views|exact R]]. }
 pose proof (and_right _ _ _ H) as O;eapply (at_result G p (s 1) _ u _ (symmetry _ _ _ E)).
 assert (n:derives G (Le (Add (s 1) (p 7)) (span p))) by (eapply (ArithmeticSelectedShiftRows.depth G (priced p) k (s 1) _ u);[apply (locals F 1);unfold r;destruct binding,bit;cbn;lia|exact O]).
 pose (ss:=row _ _ _ _ F);pose (sf:=ArithmeticSelectedShiftRows.sf _ _ _ _ ss).
 assert (raw:derives G (Le (binary (tag q) a b) (span p))) by (eapply left_equality;[exact E|exact (ArithmeticSelectedShiftRows.small G (priced p) k _ u O 3)]).
 assert (loc:forall j,j<ArithmeticGuardedStampConstructors.arity (kind binding bit)->derives G (Le (slots p s binding bit a b j) (span p))).
 { intros [|[|[|[|[|[|[|[|[|j]]]]]]]]] e;cbn [slots];first [exact n|exact (ArithmeticSelectedShiftRows.small G (priced p) k _ a L 3)|exact (ArithmeticSelectedShiftRows.small G (priced p) (next q k) _ b R 3)|exact (sf 4)|apply zero|eapply (ArithmeticSelectedShiftRows.sl _ _ _ _ ss);unfold r;destruct binding,bit;cbn;lia]. }
 pose proof (install G p (kind binding bit) (slots p s binding bit a b) (graphs F) loc n) as add.
 unfold q,r in *;destruct binding,bit;apply add;first [exact raw|exact (sf 3)|exact tt|split;[exact lc|first [exact rc|eapply ArithmeticFactTransport.transport;[|exact rc];repeat split;first [apply ArithmeticSuccessorDeductions.left_successor|apply eq_reflexivity|exact tt]]]|eapply (selected_body _ _ _ _ k b F);[do 2 eapply and_right;exact views|exact R]].
Qed.
Theorem run G p binding bit s k u (F:state G p (shape binding bit) s) (H:derives G (input p (s 1) (source (shape binding bit) s) (stamp (shape binding bit) s) k u)):derives G (target p (shape binding bit) s u).
Proof.
 set (r:=shape binding bit);set (q:=node r);fold r q in F,H|-*.
 assert (O:derives G (offset p k (binary (tag q) (s 2) (s 3)) u)) by (unfold q,r;destruct binding,bit;exact (and_right _ _ _ H)).
 pose proof (ArithmeticOffsetShiftNodeView.node_view G q (p 4) (p 5) (Succ(p 4)) (p 6) k (p 7) (s 2) (s 3) u (offset_model (graphs F)) O) as obs.
 eapply (eliminate 2 (p 4));[|exact obs];unfold raise;rewrite target_rename.
 match goal with |-derives (?D::?J) _=>pose (mv:=ArithmeticSourceModelWitnesses.under_block 2 G (p 4) D);pose proof (here J D) as data end.
 pose (f:=fun j=>2+j);pose proof (mv _ H) as h;rewrite input_rename,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in h.
 eapply (combine _ (ren f p) binding bit (ren f s) _ _ (Var 1) (Var 0) (move _ _ _ _ _ _ mv F) h (and_left _ _ _ data) (and_left _ _ _ (and_right _ _ _ data)) (and_right _ _ _ (and_right _ _ _ data))).
Qed.
End ArithmeticGuardedShiftNodes.
Print Assumptions ArithmeticGuardedShiftNodes.run.
