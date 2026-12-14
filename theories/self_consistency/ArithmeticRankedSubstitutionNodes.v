(** Eliminate the two actual recursively constructed stamps and rebuild the
    original node, including its new application-head classification. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticSubstitutionNodeView ArithmeticSourceModelWitnesses ArithmeticRankStampShiftFrame ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionRequest ArithmeticRankedSubstitutionNodeData ArithmeticRankedSubstitutionAssembly ArithmeticRankedSubstitutionChildren.
Module ArithmeticRankedSubstitutionNodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedSubstitutionResult.ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax.ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame.ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionRequest.ArithmeticRankedSubstitutionRequest ArithmeticRankedSubstitutionNodeData.ArithmeticRankedSubstitutionNodeData ArithmeticRankedSubstitutionChildren.ArithmeticRankedSubstitutionChildren.
Local Abbreviation st:=ArithmeticRankedSubstitutionRequest.node.
Local Abbreviation nd:=ArithmeticRankedRedexCases.node.
Local Abbreviation src:=ArithmeticRankedRedexCases.source.
Local Abbreviation result:=ArithmeticRankedSubstitutionRequest.output.
Definition combine G p binder bit s k j m x u a b l h r z (F:request G p (shape binder bit) s k j m x u)
 (E:derives G (Eq u (binary (tag(nd(shape binder bit))) a b))) (L:derives G (left p (shape binder bit) s m a l h))
 (V:derives G (right p (shape binder bit) s m b r z)):result G p (shape binder bit) s m u.
Proof.
 pose (q:=shape binder bit);assert (P:parts G p q s m u a b l h r z) by (constructor;[exact (st F)|exact (cap F)|exact (ArithmeticRankedSubstitutionRequest.scope F)|exact E|exact L|exact V]).
 destruct binder;[exact (ArithmeticRankedSubstitutionAssembly.binder _ _ bit _ _ _ _ _ _ _ _ _ P)|exact (ArithmeticRankedSubstitutionAssembly.application _ _ bit _ _ _ _ _ _ _ _ _ P)].
Defined.
Definition right_output G p binder bit s k j m x u a b l h (F:request G p (shape binder bit) s k j m x u)
 (E:derives G (Eq u (binary (tag(nd(shape binder bit))) a b))) (L:derives G (left p (shape binder bit) s m a l h))
 (V:derives G (local_right p (shape binder bit) s m b)):result G p (shape binder bit) s m u.
Proof.
 unfold result,ArithmeticRankedSubstitutionRequest.output;eapply open_output;[exact V|];intros K f r z mv P;rewrite result_rename.
 pose proof (mv _ E) as e;cbn [rename_formula] in e;rewrite binary_rename in e;pose proof (mv _ L) as q;rewrite left_payload_rename in q;rewrite next_rename,flag2_rename in P.
 eapply (combine _ (ren f p) binder bit (ren f s) _ _ _ _ _ _ _ _ _ r z (lift G p _ s k j m x u K f mv F) e q P).
Defined.
Definition both G p binder bit s k j m x u a b (F:request G p (shape binder bit) s k j m x u)
 (E:derives G (Eq u (binary (tag(nd(shape binder bit))) a b)))
 (L:derives G (local_left p (shape binder bit) s m a)) (V:derives G (local_right p (shape binder bit) s m b)):result G p (shape binder bit) s m u.
Proof.
 unfold result,ArithmeticRankedSubstitutionRequest.output;eapply open_output;[exact L|];intros K f l h mv P;rewrite result_rename.
 pose proof (mv _ E) as e;cbn [rename_formula] in e;rewrite binary_rename in e;pose proof (mv _ V) as v;rewrite right_rename in v;rewrite flag1_rename in P.
 eapply (right_output _ (ren f p) binder bit (ren f s) _ _ _ _ _ _ _ l h (lift G p _ s k j m x u K f mv F) e P v).
Defined.
Theorem run G p binding bit s k j m x u (F:request G p (shape binding bit) s k j m x u):result G p (shape binding bit) s m u.
Proof.
 set (r:=shape binding bit);set (q:=nd r);fold r in F|-*;pose (R:=setup (st F)).
 assert (H:derives G (replaced p k x (binary (tag q) (s 2) (s 3)) u)) by (unfold q,r;destruct binding,bit;exact (substitution F)).
 pose proof (ArithmeticSubstitutionNodeView.node_view G q (p 13) (p 14) k x (s 2) (s 3) u (operation_model R) H) as sh.
 unfold result,ArithmeticRankedSubstitutionRequest.output;eapply (eliminate 3 (p 13));[|exact sh];unfold raise;rewrite result_rename.
 match goal with |-derives (?T::?K) _=>pose proof (here K T) as obs;pose (f:=fun i=>3+i);pose (v:=ArithmeticSourceModelWitnesses.under_block 3 G (p 13) T) end.
 pose (F':=lift G p r s k j m x u _ f v F);pose proof (and_left _ _ _ obs) as eq0.
 pose proof (infer _ (ren f p) binding bit (ren f s) _ _ _ _ _ (Var 2) (Var 1) (Var 0) F' eq0 (and_left _ _ _ (and_right _ _ _ obs)) (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ obs))) (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ obs)))) as rr.
 eapply (both _ (ren f p) binding bit (ren f s) _ _ _ _ _ (Var 2) (Var 1) F' eq0 (and_left _ _ _ rr) (and_right _ _ _ rr)).
Qed.
End ArithmeticRankedSubstitutionNodes.
Print Assumptions ArithmeticRankedSubstitutionNodes.run.
