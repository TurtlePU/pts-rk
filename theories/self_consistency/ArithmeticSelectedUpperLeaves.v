(** A variable intersection is decided on the original numeral. Comparison
    of the displaced numerals follows by adding the same offset. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampShiftFrame ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticOffsetShiftIndexView ArithmeticOffsetVariableProvenance ArithmeticSelectedStampViews ArithmeticSelectedGapStorage ArithmeticSelectedGapFrame ArithmeticSelectedShiftRows ArithmeticSelectedUpperSyntax ArithmeticSelectedUpperFrame ArithmeticSelectedLowerFrame ArithmeticSelectedLowerLeaves ArithmeticAdditionOrder ArithmeticSuccessorDeductions.
Module ArithmeticSelectedUpperLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSelectedUpperSyntax.ArithmeticSelectedUpperSyntax ArithmeticSelectedUpperFrame.ArithmeticSelectedUpperFrame.
Local Abbreviation target:=ArithmeticSelectedGapFrame.target.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation compare:=ArithmeticSelectedLowerLeaves.compare.
Local Abbreviation weaken:=ArithmeticSelectedLowerLeaves.weaken.
Local Abbreviation rn:=rename_term.
Definition strict G v i d (C:derives G (Le (Succ v) i)):derives G (Le (Succ(Add v d)) (Add i d)).
Proof. eapply left_equality;[apply ArithmeticSuccessorDeductions.left_successor|apply ArithmeticAdditionOrder.left_monotone;exact C]. Defined.
Definition raised G p s k i u v c (F:state G p (Leaf true) s) (H:derives G (input p (s 1) (source (Leaf true) s) (s 3) k i u))
 (old:derives G (raw (p 5) (Succ(p 4)) Natural [s 2;v])) (E:derives G (Eq u (unary TVar c))) (N:derives G (raw (p 5) (Succ(p 4)) Natural [c;Add v (p 7)])):derives G (target p (Leaf true) s (Add i (p 7)) u).
Proof.
 pose proof (request G p (Leaf true) s k i u F H) as [ib op];pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H))) as chosen.
 eapply (compare G v i);intros K mv o C;pose (f:=weaken G K p _ s mv (row F)).
 assert (rq:ArithmeticSelectedShiftRows.request K p (Leaf true) s k (Add i (p 7)) u) by (split;[exact (mv _ ib)|exact (mv _ op)]).
 destruct o.
 - assert (oldi:derives K (raw (p 5) (Succ(p 4)) Natural [s 2;i])) by (eapply ArithmeticFactTransport.transport;[|exact (mv _ old)];repeat split;first [exact C|apply eq_reflexivity|exact tt]).
   eapply (ArithmeticSelectedShiftRows.variable K p s k (Add i (p 7)) u Datatypes.Eq (Add v (p 7)) c f rq);[|exact (mv _ E)|].
   + eapply (ArithmeticSelectedStampViews.variable_across K (p 11) (p 12) (p 13) (p 14) (p 4) (p 5) (s 1) i (s 2) (s 3) (p 8));[exact (mv _ (ArithmeticSelectedLowerFrame.before_syntax (graphs F)))|exact (mv _ (ArithmeticSelectedLowerFrame.offset_syntax (graphs F)))|exact (mv _ (ArithmeticSelectedLowerFrame.before_model (graphs F)))|exact (mv _ chosen)|exact oldi].
   + eapply ArithmeticFactTransport.transport;[|exact (mv _ N)];repeat split;first [apply addition_left;exact C|apply eq_reflexivity|exact tt].
 - exact (ArithmeticSelectedShiftRows.variable K p s k (Add i (p 7)) u Lt (Add v (p 7)) c f rq (strict _ _ _ _ C) (mv _ E) (mv _ N)).
 - exact (ArithmeticSelectedShiftRows.variable K p s k (Add i (p 7)) u Gt (Add v (p 7)) c f rq (strict _ _ _ _ C) (mv _ E) (mv _ N)).
Defined.
Theorem run G p bit s k i u (F:state G p (Leaf bit) s) (H:derives G (input p (s 1) (source (Leaf bit) s) (stamp (Leaf bit) s) k i u)):derives G (target p (Leaf bit) s (Add i (p 7)) u).
Proof.
 destruct bit;[|exact (ArithmeticSelectedShiftRows.sort _ _ _ _ _ _ (row F) (request _ _ (Leaf false) _ _ _ _ F H))].
 eapply (ArithmeticOffsetVariableProvenance.observe G (p 4) (p 5) (p 6) k (p 7) (s 2) u);[exact (ArithmeticSelectedGapStorage.shifted (ArithmeticSelectedLowerFrame.destination (graphs F)))|exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H)))|].
 intros K f above v c mv old C E N;pose proof (mv _ H) as h;rewrite input_rename,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in h;rewrite ArithmeticSelectedGapFrame.target_rename;pose (F':=move G p (Leaf true) s K f mv F).
 destruct above;[exact (raised K (ren f p) (ren f s) _ _ _ v c F' h old E N)|].
 eapply (ArithmeticSelectedShiftRows.variable K (ren f p) (ren f s) _ _ _ Lt v c (row F') (request _ _ (Leaf true) _ _ _ _ F' h));[|exact E|exact N].
 eapply transitive;[exact C|eapply transitive;[eapply and_left;exact h|apply ArithmeticAdditionCancellation.extend_right]].
Qed.
End ArithmeticSelectedUpperLeaves.
Print Assumptions ArithmeticSelectedUpperLeaves.run.
