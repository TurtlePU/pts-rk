(** Eliminate the simultaneous raw and decoration-copy branches for any
    destination property on these same children. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticSubstitutionNodeView ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData ArithmeticRankStampShiftFrame ArithmeticRankedOccurrenceInduction ArithmeticStampCopyProgram ArithmeticStampCopyChildWitnesses ArithmeticStampCopyLexicalSyntax ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalChildren ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticStampCopyChildrenAt.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticStampCopyLexicalStorage.ArithmeticStampCopyLexicalStorage.
Local Abbreviation rn:=rename_term.
Local Abbreviation fs:=(nat->term).
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation raw:=ArithmeticStampCopyLexicalChildren.raw.
Local Abbreviation labels:=ArithmeticStampCopyLexicalChildren.labels.
Local Abbreviation core:=ArithmeticStampCopyLexicalSyntax.core.
Definition copies G p b v s k a X (T:tables G p) (CP:derives G (copied p k (source (shape b v) s) (stamp (shape b v) s) a))
 (go:forall K f l r,ext G K f->derives K (labels (ren f p) b v (ren f s) (rn f k) (rn f a) l r)->derives K (rename_formula f X)):derives G X.
Proof. eapply (eliminate 2 (p 20));[|exact (ArithmeticStampCopyChildWitnesses.observe G p b v s k a T CP)];unfold raise;eapply (go _ (fun i=>2+i) (Var 1) (Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Defined.
Theorem observe G p b v s k j x u a X (T:tables G p)
 (C:derives G (core p (s 1) (source (shape b v) s) (stamp (shape b v) s) k j x u a))
 (go:forall K f x1 x2 y l r,ext G K f->derives K (raw (ren f p) b v (ren f s) (rn f k) (rn f x) (rn f u) x1 x2 y)->derives K (labels (ren f p) b v (ren f s) (rn f k) (rn f a) l r)->derives K (rename_formula f X)):derives G X.
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ C)) as z;pose proof (and_left _ _ _ z) as op;pose proof (and_right _ _ _ z) as cp.
 pose (q:=node(shape b v));assert (o:derives G (replaced p k x (binary (tag q) (s 2) (s 3)) u)) by (destruct b,v;exact op).
 eapply (eliminate 3 (p 4));[|exact (ArithmeticSubstitutionNodeView.node_view G q (p 4) (p 5) k x (s 2) (s 3) u (syntax T) o)];unfold raise.
 match goal with |-derives (?D::?J) _=>pose (f:=fun i=>3+i);pose (mv:=ArithmeticSourceModelWitnesses.under_block 3 G (p 4) D);pose proof (here J D) as data end.
 pose proof (mv _ cp) as cp';unfold copied in cp';rewrite ArithmeticStampCopyProgram.copied_rename,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in cp'.
 eapply (copies _ (ren f p) b v (ren f s) (rn f k) (rn f a) _ (lift _ _ _ _ mv T) cp');intros K h l r w d;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (w _ data) as rr;rewrite ArithmeticSubstitutionNodeView.point_rename in rr;unfold up in rr;cbn [rename_term] in rr;repeat rewrite rename_term_comp in rr.
 assert (hr:forall i,ren h (ren f p) i=ren (fun i=>h(f i)) p i) by (intro i;apply rename_term_comp).
 assert (hs:forall i,ren h (ren f s) i=ren (fun i=>h(f i)) s i) by (intro i;apply rename_term_comp).
 unfold labels in d;rewrite !rename_term_comp,(ArithmeticStampCopyChildWitnesses.point_ext _ _ _ _ _ _ _ _ _ _ hr hs) in d.
 eapply (go K (fun i=>h(f i)) (rn h (Var 2)) (rn h (Var 1)) (rn h (Var 0)) l r (ArithmeticRankedOccurrenceInduction.compose _ _ _ f h mv w));[exact rr|exact d].
Qed.
End ArithmeticStampCopyChildrenAt.
Print Assumptions ArithmeticStampCopyChildrenAt.observe.
