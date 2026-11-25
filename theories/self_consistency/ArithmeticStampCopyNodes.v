(** Eliminate the two actual recursively constructed stamps and rebuild the
    original node, including its new application-head classification. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticSubstitutionNodeView ArithmeticSourceModelWitnesses ArithmeticRankStampShiftFrame ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionRequest ArithmeticRankedSubstitutionNodeData ArithmeticRankedSubstitutionAssembly ArithmeticRankedSubstitutionChildren ArithmeticRankedOccurrenceInduction ArithmeticStampCopyProgram ArithmeticStampCopyResult ArithmeticStampCopyMotive ArithmeticStampCopyFrame ArithmeticStampCopyStorage ArithmeticStampCopyNodeRows ArithmeticSubstitutionBinaryConstructors.
Module ArithmeticStampCopyNodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedSubstitutionResult.ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax.ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame.ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionRequest.ArithmeticRankedSubstitutionRequest ArithmeticRankedSubstitutionNodeData.ArithmeticRankedSubstitutionNodeData ArithmeticRankedSubstitutionChildren.ArithmeticRankedSubstitutionChildren.

Local Abbreviation st:=ArithmeticRankedSubstitutionRequest.node.
Local Abbreviation nd:=ArithmeticRankedRedexCases.node.
Local Abbreviation step:=ArithmeticStampCopyFrame.target.
Local Abbreviation op:=ArithmeticStampCopyResult.output.
Local Abbreviation cp:=ArithmeticStampCopyResult.payload.
Local Abbreviation graph:=ArithmeticStampCopyStorage.tables.
Local Abbreviation ih:=ArithmeticStampCopyFrame.mapped.
Local Abbreviation tr:=ArithmeticStampCopyFrame.target_rename.
Definition cop_left p r (s:nat->term) k m a:=op p k (s 2) (s 4) m a (s 6) (first_flag r s).
Definition cop_right p r (s:nat->term) k m b:=op p (next (nd r) k) (s 3) (s 5) (next (nd r) m) b (s 7) (second_flag r s).
Lemma right_ren p r s k m b f:rename_formula f (cop_right p r s k m b)=cop_right (ren f p) r (ren f s) (rename_term f k) (rename_term f m) (rename_term f b).
Proof. unfold cop_right;rewrite ArithmeticStampCopyResult.output_rename,!next_rename,flag2_rename;reflexivity. Qed.
Definition local_payload p r (s:nat->term) k m a l h:=cp p k (s 2) (s 4) m a (s 6) (first_flag r s) l h.
Lemma left_ren p r s k m a l h f:rename_formula f (local_payload p r s k m a l h)=local_payload (ren f p) r (ren f s) (rename_term f k) (rename_term f m) (rename_term f a) (rename_term f l) (rename_term f h).
Proof. unfold local_payload;rewrite ArithmeticStampCopyResult.payload_rename,flag1_rename;reflexivity. Qed.
Definition infer G p binding bit s k j m x u a b y (F:request G p (shape binding bit) s k j m x u)
 (I:ih G p (shape binding bit) s)
 (E:derives G (Eq u (binary (tag(nd(shape binding bit))) a b)))
 (LK:derives G (ArithmeticSubstitutionBinaryConstructors.link (nd(shape binding bit)) (p 14) (Succ(p 13)) x y))
 (L:derives G (replaced p k x (s 2) a)) (V:derives G (replaced p (next (nd(shape binding bit)) k) y (s 3) b)):
 derives G (And (cop_left p (shape binding bit) s k m a) (cop_right p (shape binding bit) s k m b)).
Proof.
 set (r:=shape binding bit);set (q:=nd r);fold r q in F,E,LK,L,V|-*.
 pose proof (child_inputs G p binding bit s k j m x u a b y F E LK L V) as inputs.
 assert (left_ih:derives G (ArithmeticStampCopyMotive.action p (s 0) (s 1) (s 2) (s 4) (s 6) (first_flag r s))) by (unfold r;destruct binding,bit;exact (fst I)).
 assert (right_ih:derives G (ArithmeticStampCopyMotive.action p (s 0) (next q (s 1)) (s 3) (s 5) (s 7) (second_flag r s))) by (unfold q,r;destruct binding,bit;exact (snd I)).
 apply and_intro;[eapply ArithmeticStampCopyMotive.use;[exact left_ih|eapply and_left;exact inputs]|eapply ArithmeticStampCopyMotive.use;[exact right_ih|eapply and_right;exact inputs]].
Qed.

Definition right_output G p binding bit s k j m x u a b l h (F:request G p (shape binding bit) s k j m x u) (T:graph G p)
 (E:derives G (Eq u (binary (tag(nd(shape binding bit))) a b))) (L:derives G (local_payload p (shape binding bit) s k m a l h))
 (V:derives G (cop_right p (shape binding bit) s k m b)):derives G (step p (shape binding bit) s k m u).
Proof.
 eapply ArithmeticStampCopyResult.open_output;[exact V|];intros K f r z mv P;rewrite tr.
 pose proof (mv _ E) as e;cbn [rename_formula] in e;rewrite binary_rename in e;pose proof (mv _ L) as q;rewrite left_ren in q;rewrite !next_rename,flag2_rename in P.
 eapply (ArithmeticStampCopyNodeRows.combine _ (ren f p) binding bit (ren f s) _ _ _ _ _ _ _ _ _ r z (lift G p _ s k j m x u K f mv F) (ArithmeticStampCopyStorage.lift G p K f mv T) e);first [eapply and_left;exact q|eapply and_left;exact P|eapply and_right;exact q|eapply and_right;exact P].
Defined.
Definition both G p binding bit s k j m x u a b (F:request G p (shape binding bit) s k j m x u) (T:graph G p)
 (E:derives G (Eq u (binary (tag(nd(shape binding bit))) a b)))
 (L:derives G (cop_left p (shape binding bit) s k m a)) (V:derives G (cop_right p (shape binding bit) s k m b)):derives G (step p (shape binding bit) s k m u).
Proof.
 eapply ArithmeticStampCopyResult.open_output;[exact L|];intros K f l h mv P;rewrite tr.
 pose proof (mv _ E) as e;cbn [rename_formula] in e;rewrite binary_rename in e;pose proof (mv _ V) as v;rewrite right_ren in v;rewrite flag1_rename in P.
 eapply (right_output _ (ren f p) binding bit (ren f s) _ _ _ _ _ _ _ l h (lift G p _ s k j m x u K f mv F) (ArithmeticStampCopyStorage.lift G p K f mv T) e P v).
Defined.
Theorem run G p binding bit s k j m x u (F:request G p (shape binding bit) s k j m x u) (T:graph G p) (I:ih G p (shape binding bit) s):derives G (step p (shape binding bit) s k m u).
Proof.
 set (r:=shape binding bit);set (q:=nd r);fold r in F|-*;pose (R:=setup (st F)).
 assert (H:derives G (replaced p k x (binary (tag q) (s 2) (s 3)) u)) by (unfold q,r;destruct binding,bit;exact (substitution F)).
 pose proof (ArithmeticSubstitutionNodeView.node_view G q (p 13) (p 14) k x (s 2) (s 3) u (operation_model R) H) as sh.
 eapply (eliminate 3 (p 13));[|exact sh];unfold raise;rewrite tr.
 match goal with |-derives (?T::?K) _=>pose proof (here K T) as obs;pose (f:=fun i=>3+i);pose (v:=ArithmeticSourceModelWitnesses.under_block 3 G (p 13) T) end.
 pose (F':=lift G p r s k j m x u _ f v F);pose proof (and_left _ _ _ obs) as eq0.
 pose proof (infer _ (ren f p) binding bit (ren f s) _ _ _ _ _ (Var 2) (Var 1) (Var 0) F' (ArithmeticStampCopyFrame.move G p r s _ f v I) eq0 (and_left _ _ _ (and_right _ _ _ obs)) (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ obs))) (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ obs)))) as rr.
 eapply (both _ (ren f p) binding bit (ren f s) _ _ _ _ _ (Var 2) (Var 1) F' (ArithmeticStampCopyStorage.lift G p _ f v T) eq0 (and_left _ _ _ rr) (and_right _ _ _ rr)).
Qed.
End ArithmeticStampCopyNodes.
Print Assumptions ArithmeticStampCopyNodes.run.
