(** Exact numerical offset comparisons discharge every leaf in the fresh
    interval. No typing or numerical grade of a free variable is needed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankStampShiftFrame ArithmeticOffsetVariableProvenance ArithmeticOffsetShiftCoherenceOperations ArithmeticSelectedStampProgram ArithmeticSelectedStampCases ArithmeticSelectedGapSyntax ArithmeticSelectedGapStorage ArithmeticSelectedGapFrame ArithmeticSelectedShiftRows.
Module ArithmeticSelectedGapLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSelectedGapSyntax.ArithmeticSelectedGapSyntax ArithmeticSelectedGapStorage.ArithmeticSelectedGapStorage ArithmeticSelectedGapFrame.ArithmeticSelectedGapFrame.
Local Abbreviation sortq:=ArithmeticSelectedStampProgram.SortLeaf.
Local Abbreviation varq:=ArithmeticSelectedStampProgram.VarLeaf.
Local Abbreviation fs:=(nat->term).
Definition row G p r s (F:state G p r s):ArithmeticSelectedShiftRows.source_row G p r s.
Proof. constructor;[exact (graphs F)|exact (locals F)|exact (parent F)]. Defined.
Definition request G p r s k i u (H:derives G (input p k i (source r s) u)):ArithmeticSelectedShiftRows.request G p r s k i u.
Proof. split;[exact (query_index _ _ _ _ _ _ H)|exact (and_right _ _ _ (and_right _ _ _ H))]. Defined.
Definition sort G p s k i u (F:state G p (Leaf false) s) (H:derives G (input p k i (source (Leaf false) s) u)):derives G (target p (Leaf false) s i u).
Proof. exact (ArithmeticSelectedShiftRows.sort _ _ _ _ _ _ (row _ _ _ _ F) (request _ _ (Leaf false) _ _ _ _ H)). Defined.
Definition variable G p s k i u (above:bool) v c (F:state G p (Leaf true) s) (H:derives G (input p k i (source (Leaf true) s) u))
 (C:derives G (if above then Le (Succ i) v else Le (Succ v) i)) (E:derives G (Eq u (unary TVar c)))
 (N:derives G (ArithmeticCheckerFacts.fact (p 5) (Succ(p 4)) Natural [c;v])):derives G (target p (Leaf true) s i u).
Proof. destruct above;[exact (ArithmeticSelectedShiftRows.variable _ _ _ _ _ _ Gt v c (row _ _ _ _ F) (request _ _ (Leaf true) _ _ _ _ H) C E N)|exact (ArithmeticSelectedShiftRows.variable _ _ _ _ _ _ Lt v c (row _ _ _ _ F) (request _ _ (Leaf true) _ _ _ _ H) C E N)]. Defined.
Theorem run G p bit s k i u (F:state G p (Leaf bit) s) (H:derives G (input p k i (source (Leaf bit) s) u)):derives G (target p (Leaf bit) s i u).
Proof.
 destruct bit;[|exact (sort _ _ _ _ _ _ F H)].
 eapply (ArithmeticOffsetVariableProvenance.gap G (p 4) (p 5) (p 6) k (p 7) i (s 2) u);[exact (shifted (graphs F))|exact (and_right _ _ _ (and_right _ _ _ H))|exact (and_left _ _ _ H)|exact (and_left _ _ _ (and_right _ _ _ H))|].
 intros K f above v c mv C E N;pose proof (mv _ H) as h;rewrite input_rename,ArithmeticRankStampShiftFrame.source_rename in h;rewrite target_rename;eapply (variable _ (ren f p) (ren f s) _ _ _ above v c (move _ _ _ _ _ _ mv F) h C E N).
Qed.
End ArithmeticSelectedGapLeaves.
Print Assumptions ArithmeticSelectedGapLeaves.run.
