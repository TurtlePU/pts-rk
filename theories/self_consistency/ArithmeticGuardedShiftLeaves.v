(** The offset changes only the numeral inside a variable leaf. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticPairDeductions ArithmeticNormalConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampShiftFrame ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticOffsetVariableProvenance ArithmeticOffsetShiftCoherenceOperations ArithmeticGuardedStampProgram ArithmeticSelectedGapSyntax ArithmeticSelectedShiftRows ArithmeticGuardedShiftStorage ArithmeticGuardedShiftSyntax ArithmeticGuardedShiftFrame.
Module ArithmeticGuardedShiftLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticGuardedShiftStorage.ArithmeticGuardedShiftStorage ArithmeticGuardedShiftSyntax.ArithmeticGuardedShiftSyntax ArithmeticGuardedShiftFrame.ArithmeticGuardedShiftFrame.
Local Abbreviation fs:=(nat->term).
Local Abbreviation cq:=ArithmeticGuardedStampProgram.Leaf.
Local Abbreviation priced p:=(ArithmeticGuardedShiftStorage.grade p (p 0)).
Local Abbreviation offset:=ArithmeticSelectedGapSyntax.offset.
Definition slots (p s:fs) c i:=match i with 0=>Add (s 1) (p 7)|3=>c|7=>s 3|_=>Zero end.
Definition leaf G p bit s k u c (F:state G p (Leaf bit) s) (O:derives G (offset p k (source (Leaf bit) s) u))
 (E:derives G (Eq u (unary (ArithmeticNormalConstructors.leaf_tag bit) c))):derives G (target p (Leaf bit) s u).
Proof.
 eapply (at_result G p (s 1) _ u _ (symmetry _ _ _ E));pose (ss:=row _ _ _ _ F).
 assert (n:derives G (Le (Add (s 1) (p 7)) (span p))) by (eapply (ArithmeticSelectedShiftRows.depth G (priced p) k (s 1) _ u);[apply (locals F 1);destruct bit;cbn;lia|exact O]).
 assert (t:derives G (Le (unary (ArithmeticNormalConstructors.leaf_tag bit) c) (span p))) by (eapply left_equality;[exact E|exact (ArithmeticSelectedShiftRows.small G (priced p) k _ u O 3)]).
 assert (cb:derives G (Le c (span p))) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact t]).
 pose (sf:=ArithmeticSelectedShiftRows.sf _ _ _ _ ss).
 destruct bit;[eapply (install G p (cq true) (slots p s c) (graphs F))|eapply (install G p (cq false) (slots p s c) (graphs F))];try exact n;try exact t;try exact (sf 3);try exact tt.
 all: intros [|[|[|[|[|[|[|[|i]]]]]]]] e;cbn [slots];first [exact n|exact cb|exact (sf 3)|apply zero|cbn in e;lia].
Defined.
Theorem run G p bit s k u (F:state G p (Leaf bit) s) (H:derives G (input p (s 1) (source (Leaf bit) s) (stamp (Leaf bit) s) k u)):derives G (target p (Leaf bit) s u).
Proof.
 pose proof (and_right _ _ _ H) as O;destruct bit.
 - eapply (ArithmeticOffsetVariableProvenance.observe G (p 4) (p 5) (p 6) k (p 7) (s 2) u);[exact (offset_model (graphs F))|exact O|].
   intros K f above v c mv N C E P;pose proof (mv _ H) as h;rewrite input_rename,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in h;rewrite target_rename;eapply (leaf _ (ren f p) true (ren f s) _ _ c (move _ _ _ _ _ _ mv F) (and_right _ _ _ h) E).
 - exact (leaf G p false s k u (s 2) F O (ArithmeticOffsetShiftCoherenceOperations.sort_value G (p 4) (p 5) (Succ(p 4)) (p 6) k (p 7) (s 2) u (offset_model (graphs F)) O)).
Qed.
End ArithmeticGuardedShiftLeaves.
Print Assumptions ArithmeticGuardedShiftLeaves.run.
