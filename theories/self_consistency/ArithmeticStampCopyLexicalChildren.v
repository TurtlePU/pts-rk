(** Open both finite observers at precisely the same source node. Shifting
    below a binder refers to the original argument and the unchanged stamp. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBinaryConstructors ArithmeticSubstitutionNodeView ArithmeticRankedSubstitutionNodeData ArithmeticRankStampShiftFrame ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax ArithmeticStampCopyLexicalFrame ArithmeticStampCopyChildWitnesses.
Module ArithmeticStampCopyLexicalChildren.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticStampCopyLexicalStorage.ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax.ArithmeticStampCopyLexicalSyntax ArithmeticStampCopyLexicalFrame.ArithmeticStampCopyLexicalFrame.
Local Abbreviation fs:=(nat->term).
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation nd b v:=(node (shape b v)).
Local Abbreviation src:=ArithmeticRankedRedexCases.source.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition raw (p:fs) b v (s:fs) k x u x1 x2 y:=ArithmeticSubstitutionNodeView.point (nd b v) (p 5) (Succ(p 4)) k x (s 2) (s 3) u x1 x2 y.
Definition labels:=ArithmeticStampCopyChildWitnesses.point.
Definition request mode p b v s k j i x u a:=input mode p (s 1) (src (shape b v) s) (stamp (shape b v) s) k j i x u a.
Lemma request_ren m p b v s k j i x u a f:rename_formula f (request m p b v s k j i x u a)=request m (ren f p) b v (ren f s) (rename_term f k) (rename_term f j) (rename_term f i) (rename_term f x) (rename_term f u) (rename_term f a).
Proof. unfold request;rewrite input_rename,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename;reflexivity. Qed.
Definition assembly mode b v:=forall G p s k j i x u a x1 x2 y l r,state G mode p (shape b v) s->derives G (request mode p b v s k j i x u a)->
 derives G (raw p b v s k x u x1 x2 y)->derives G (labels p b v s k a l r)->derives G (out mode p j i u a).
Definition after_raw G mode p b v s k j i x u a x1 x2 y (F:state G mode p (shape b v) s) (H:derives G (request mode p b v s k j i x u a))
 (O:derives G (raw p b v s k x u x1 x2 y)) (go:assembly mode b v):derives G (out mode p j i u a).
Proof.
 pose proof (and_left _ _ _ H) as z;pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ z))) as cp.
 eapply (eliminate 2 (p 20));[|exact (ArithmeticStampCopyChildWitnesses.observe G p b v s k a (graphs F) cp)];unfold raise;rewrite out_rename.
 match goal with |-derives (?D::?J) _=>pose (f:=fun i=>2+i);pose (mv:=ArithmeticSourceModelWitnesses.under_block 2 G (p 20) D);pose proof (here J D) as data end.
 pose proof (mv _ H) as h;rewrite request_ren in h;pose proof (mv _ O) as rr;unfold raw in rr;rewrite ArithmeticSubstitutionNodeView.point_rename in rr.
 exact (go _ (ren f p) (ren f s) _ _ _ _ _ _ _ _ _ (Var 1) (Var 0) (move G mode p _ s _ f mv F) h rr data).
Defined.
Theorem open_node G mode p b v s k j i x u a (F:state G mode p (shape b v) s) (H:derives G (request mode p b v s k j i x u a))
 (go:assembly mode b v):derives G (out mode p j i u a).
Proof.
 pose proof (and_left _ _ _ H) as z;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ z))) as op.
 assert (o:derives G (replaced p k x (binary (tag(nd b v)) (s 2) (s 3)) u)) by (destruct b,v;exact op).
 eapply (eliminate 3 (p 4));[|exact (ArithmeticSubstitutionNodeView.node_view G (nd b v) (p 4) (p 5) k x (s 2) (s 3) u (syntax(graphs F)) o)];unfold raise;rewrite out_rename.
 match goal with |-derives (?D::?J) _=>pose (f:=fun i=>3+i);pose (mv:=ArithmeticSourceModelWitnesses.under_block 3 G (p 4) D);pose proof (here J D) as data end.
 pose proof (mv _ H) as h;rewrite request_ren in h;exact (after_raw _ mode (ren f p) b v (ren f s) _ _ _ _ _ _ (Var 2) (Var 1) (Var 0) (move G mode p _ s _ f mv F) h data go).
Qed.
Theorem cores G A p b v s k j x u a x1 x2 y l r (F:frame G A p (shape b v) s) (parent0:derives G (core p (s 1) (src (shape b v) s) (stamp (shape b v) s) k j x u a))
 (O:derives G (raw p b v s k x u x1 x2 y)) (C:derives G (labels p b v s k a l r)):
 derives G (And (core p (s 1) (s 2) (s 4) k j x x1 l) (core p (next(nd b v) (s 1)) (s 3) (s 5) (next(nd b v) k) (next(nd b v) j) y x2 r)).
Proof.
 pose proof (and_left _ _ _ parent0) as jd;pose proof (and_left _ _ _ (and_right _ _ _ parent0)) as of0.
 pose proof (and_left _ _ _ (and_right _ _ _ O)) as lk;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ O))) as lop;pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ O))) as rop;pose proof (and_left _ _ _ (and_right _ _ _ C)) as lcp;pose proof (and_right _ _ _ (and_right _ _ _ C)) as rcp.
 assert (of1:derives G (shifted p (next(nd b v) j) y)).
 { destruct b.
   - assert (dim:derives G (Le (Succ(s 1)) (p 0))) by (destruct v;destruct (premises F) as [a0 b0];apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 0)) Context [s 0;Succ(s 1);s 3;s 5;s 7;s 9] 1 b0)).
     destruct v; eapply next_now;first [exact (graphs F)|eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact jd|exact dim]|exact of0|exact lk].
   - eapply ArithmeticFactTransport.transport;[|exact of0];repeat split;first [exact lk|apply eq_reflexivity|exact tt]. }
 apply and_intro;unfold core;repeat first [exact jd|exact of0|exact of1|exact lop|exact rop|exact lcp|exact rcp|solve [destruct b,v;first [apply ArithmeticSuccessorDeductions.successor_monotone;exact jd|exact jd]]|apply and_intro].
Qed.
Theorem child_cores G mode p b v s k j i x u a x1 x2 y l r (F:state G mode p (shape b v) s) (H:derives G (request mode p b v s k j i x u a))
 (O:derives G (raw p b v s k x u x1 x2 y)) (C:derives G (labels p b v s k a l r)):
 derives G (And (core p (s 1) (s 2) (s 4) k j x x1 l) (core p (next(nd b v) (s 1)) (s 3) (s 5) (next(nd b v) k) (next(nd b v) j) y x2 r)).
Proof. exact (cores G (motive mode) p b v s k j x u a x1 x2 y l r F (and_left _ _ _ H) O C). Qed.
End ArithmeticStampCopyLexicalChildren.
Print Assumptions ArithmeticStampCopyLexicalChildren.child_cores.
