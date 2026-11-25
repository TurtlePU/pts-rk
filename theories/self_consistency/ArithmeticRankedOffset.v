(** Transport the original numerical rank decoration through any witnessed
    offset in one fixed observer, independent of the number of binders. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticShiftVariableShape ArithmeticOffsetVariableShape ArithmeticOffsetShiftProgram ArithmeticOffsetShiftNodeView ArithmeticOffsetShiftCoherenceOperations ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampShiftFrame ArithmeticRankedOccurrenceInduction ArithmeticRankedOffsetSyntax ArithmeticRankedOffsetRules.
Module ArithmeticRankedOffset.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedOffsetSyntax.ArithmeticRankedOffsetSyntax ArithmeticRankedOffsetRules.ArithmeticRankedOffsetRules.
Definition variable G p s j m u (F:state G p (Leaf true) s) (H:derives G (moved p j (source (Leaf true) s) u)) (C:derives G (scoped p m u)):derives G (out p (Leaf true) s m u).
Proof.
 pose proof (ArithmeticOffsetVariableShape.variable_view G (p 8) (p 10) (p 9) j (p 11) (s 2) u (snd (models F)) H) as sh.
 eapply (eliminate 1 (p 8));[|exact sh];unfold raise;rewrite out_rename.
 match goal with |-derives (?T::?J) _=>pose (f:=fun i=>1+i);pose (b:=ArithmeticSourceModelWitnesses.under_block 1 G (p 8) T) end.
 pose proof (b _ C) as cs;unfold scoped in cs;rewrite ArithmeticCheckerFacts.fact_rename in cs.
 eapply (leaf _ (ren f p) true (ren f s) (rename_term f m) (rename_term f u) (Var 0) (lift _ _ _ _ _ f b F) cs);apply here.
Defined.
Definition node_case G p binder bit s j m u (F:state G p (shape binder bit) s) (H:derives G (moved p j (source (shape binder bit) s) u)) (C:derives G (scoped p m u)):derives G (out p (shape binder bit) s m u).
Proof.
 set (k:=shape binder bit);set (q:=node k);fold k in F,H|-*.
 assert (hh:derives G (moved p j (binary (tag q) (s 2) (s 3)) u)) by (unfold q,k;destruct binder,bit;exact H).
 pose proof (ArithmeticOffsetShiftNodeView.node_view G q (p 8) (p 10) (Succ(p 8)) (p 9) j (p 11) (s 2) (s 3) u (snd (models F)) hh) as sh.
 eapply (eliminate 2 (p 8));[|exact sh];unfold raise;rewrite out_rename.
 match goal with |-derives (?T::?J) _=>pose proof (here J T) as obs;pose (f:=fun i=>2+i);pose (b:=ArithmeticSourceModelWitnesses.under_block 2 G (p 8) T) end.
 pose proof (b _ C) as cs;unfold scoped in cs;rewrite ArithmeticCheckerFacts.fact_rename in cs.
 eapply (nodes _ (ren f p) binder bit (ren f s) (rename_term f j) (rename_term f m) (rename_term f u) (Var 1) (Var 0) (lift _ _ _ _ _ f b F) cs);[eapply and_left;exact obs|eapply and_left;eapply and_right;exact obs|do 2 eapply and_right;exact obs].
Defined.
Definition literal G p k s j m u (F:state G p k s) (H:derives G (moved p j (source k s) u)) (C:derives G (scoped p m u)):derives G (out p k s m u).
Proof.
 destruct k as [[]|bit|bit];[eapply variable| |eapply (node_case G p true bit)|eapply (node_case G p false bit)];try eassumption.
 eapply leaf;[exact F|exact C|eapply ArithmeticOffsetShiftCoherenceOperations.sort_value;[exact (snd (models F))|exact H]].
Defined.
Definition local G p (M:setup G p):ArithmeticRankedOccurrenceInduction.local G motive p.
Proof.
 intros k s d n t l g h B ed en et el eg eh C F I O.
 assert (st:state G p k s).
 { constructor;[exact M|exact B|exact C| |exact I]. eapply ArithmeticFactTransport.transport;[|exact O];repeat split;first [apply symmetry;assumption|exact tt]. }
 apply introduce;intros K f b j m u shift scope.
 pose proof (b _ et) as e;cbn [rename_formula] in e;rewrite ArithmeticRankStampShiftFrame.source_rename in e.
 assert (sx:derives K (moved (ren f p) j (source k (ren f s)) u)).
 { eapply ArithmeticFactTransport.transport;[|exact shift];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact e|split;[apply eq_reflexivity|exact tt]]]]. }
 pose proof (literal K (ren f p) k (ren f s) j m u (lift G p k s K f b st) sx scope) as out0.
 pose proof (b _ el) as sl;cbn [rename_formula] in sl;rewrite ArithmeticRankStampShiftFrame.stamp_rename in sl.
 pose proof (b _ eg) as sg;cbn [rename_formula] in sg;rewrite ArithmeticRankStampShiftFrame.grade_rename in sg.
 pose proof (b _ eh) as sf;cbn [rename_formula] in sf;rewrite ArithmeticRankStampShiftFrame.flag_rename in sf.
 eapply ArithmeticFactTransport.transport;[|exact out0];split;[exact (b _ ed)|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact sl|split;[exact sg|split;[exact sf|exact tt]]]]]].
Defined.
Theorem offset G p d n t l g h j m u (M:setup G p) (O:derives G (entry p d n t l g h)) (H:derives G (moved p j t u)) (C:derives G (scoped p m u)):derives G (fact (p 5) (p 4) d m u l g h).
Proof.
 eapply (use G p d n t l g h j m u);[|exact H|exact C].
 eapply (ArithmeticRankedOccurrenceInduction.run G motive p);[exact (fst(fst(fst(fst M))))|intros K f b;exact (local K (ren f p) (lift_setup G p K f b M))|exact O].
Qed.
End ArithmeticRankedOffset.
Print Assumptions ArithmeticRankedOffset.offset.
