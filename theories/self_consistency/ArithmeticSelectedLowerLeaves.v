(** Below the shift cutoff a selected variable keeps its original grade.
    A displaced numeral stays strictly above every such selector. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampShiftFrame ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticOffsetShiftIndexView ArithmeticOffsetVariableProvenance ArithmeticSelectedStampViews ArithmeticSelectedGapStorage ArithmeticSelectedGapFrame ArithmeticSelectedShiftRows ArithmeticSelectedLowerSyntax ArithmeticSelectedLowerFrame.
Module ArithmeticSelectedLowerLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSelectedLowerSyntax.ArithmeticSelectedLowerSyntax ArithmeticSelectedLowerFrame.ArithmeticSelectedLowerFrame.
Local Abbreviation target:=ArithmeticSelectedGapFrame.target.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation extends G K:=(forall F,derives G F->derives K F).
Definition weaken G K p r s (m:extends G K) (F:ArithmeticSelectedShiftRows.source_row G p r s):ArithmeticSelectedShiftRows.source_row K p r s.
Proof. constructor;[constructor;first [exact (m _ (ArithmeticSelectedGapStorage.shifted (ArithmeticSelectedShiftRows.tables0 F)))|exact (m _ (ArithmeticSelectedGapStorage.graph (ArithmeticSelectedShiftRows.tables0 F)))|exact (m _ (ArithmeticSelectedGapStorage.room (ArithmeticSelectedShiftRows.tables0 F)))]|intros i e;exact (m _ (ArithmeticSelectedShiftRows.bound F i e))|exact (m _ (ArithmeticSelectedShiftRows.certified F))]. Defined.
Definition order o v i:=match o with Datatypes.Eq=>Eq v i|Lt=>Le (Succ v) i|Gt=>Le (Succ i) v end.
Definition compare G v i X (go:forall K (m:extends G K) o,derives K (order o v i)->derives K X):derives G X.
Proof.
 eapply or_elim;[exact (ArithmeticDiscreteOrder.compare G v i)| |].
 - eapply or_elim;[apply (ArithmeticDiscreteOrder.discrete _ v i);apply here| |].
   + eapply (go _ (fun F x=>under _ _ _ (under _ _ _ x)) Datatypes.Eq);apply here.
   + eapply (go _ (fun F x=>under _ _ _ (under _ _ _ x)) Lt);apply here.
 - eapply (go _ (fun F x=>under _ _ _ x) Gt);apply here.
Defined.
Definition below G p s k i u v c (F:state G p (Leaf true) s) (H:derives G (input p (s 1) (source (Leaf true) s) (s 3) k i u))
 (old:derives G (raw (p 5) (Succ(p 4)) Natural [s 2;v])) (E:derives G (Eq u (unary TVar c))) (N:derives G (raw (p 5) (Succ(p 4)) Natural [c;v])):derives G (target p (Leaf true) s i u).
Proof.
 eapply (compare G v i);intros K mv o C;pose (f:=weaken G K p _ s mv (row F));pose proof (request _ _ (Leaf true) _ _ _ _ H) as [ib op];assert (rq:ArithmeticSelectedShiftRows.request K p (Leaf true) s k i u) by (split;[exact (mv _ ib)|exact (mv _ op)]).
 destruct o;[|exact (ArithmeticSelectedShiftRows.variable K p s k i u Lt v c f rq C (mv _ E) (mv _ N))|exact (ArithmeticSelectedShiftRows.variable K p s k i u Gt v c f rq C (mv _ E) (mv _ N))].
 assert (oldi:derives K (raw (p 5) (Succ(p 4)) Natural [s 2;i])) by (eapply ArithmeticFactTransport.transport;[|exact (mv _ old)];repeat split;first [exact C|apply eq_reflexivity|exact tt]).
 assert (ni:derives K (raw (p 5) (Succ(p 4)) Natural [c;i])) by (eapply ArithmeticFactTransport.transport;[|exact (mv _ N)];repeat split;first [exact C|apply eq_reflexivity|exact tt]).
 eapply (ArithmeticSelectedShiftRows.variable K p s k i u Datatypes.Eq v c f rq);[|exact (mv _ E)|exact ni].
 eapply (ArithmeticSelectedStampViews.variable_across K (p 11) (p 12) (p 13) (p 14) (p 4) (p 5) (s 1) i (s 2) (s 3) (p 8));[exact (mv _ (before_syntax (graphs F)))|exact (mv _ (offset_syntax (graphs F)))|exact (mv _ (before_model (graphs F)))|exact (mv _ (and_left _ _ _ (and_right _ _ _ H)))|exact oldi].
Defined.
Theorem run G p bit s k i u (F:state G p (Leaf bit) s) (H:derives G (input p (s 1) (source (Leaf bit) s) (stamp (Leaf bit) s) k i u)):derives G (target p (Leaf bit) s i u).
Proof.
 destruct bit;[|exact (ArithmeticSelectedShiftRows.sort _ _ _ _ _ _ (row F) (request _ _ (Leaf false) _ _ _ _ H))].
 eapply (ArithmeticOffsetVariableProvenance.observe G (p 4) (p 5) (p 6) k (p 7) (s 2) u);[exact (ArithmeticSelectedGapStorage.shifted (destination (graphs F)))|exact (and_right _ _ _ (and_right _ _ _ H))|].
 intros K f above v c mv old C E N;pose proof (mv _ H) as h;rewrite input_rename,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in h;rewrite ArithmeticSelectedGapFrame.target_rename;pose (F':=move G p (Leaf true) s K f mv F).
 destruct above;[|exact (below K (ren f p) (ren f s) _ _ _ v c F' h old E N)].
 eapply (ArithmeticSelectedShiftRows.variable K (ren f p) (ren f s) _ _ _ Gt (Add v (rename_term f (p 7))) c (row F') (request _ _ (Leaf true) _ _ _ _ h));[|exact E|exact N].
 eapply transitive;[eapply and_left;exact h|eapply transitive;[exact C|apply ArithmeticAdditionCancellation.extend_right]].
Qed.
End ArithmeticSelectedLowerLeaves.
Print Assumptions ArithmeticSelectedLowerLeaves.run.
