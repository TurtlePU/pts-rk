(** Discharge the deadline's query obligations at an actual rigid copy.
    A surviving lambda body and a selected lambda argument both force a
    lambda at the output. A surviving variable has no binary children. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticBinaryConstructors
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData
 ArithmeticUniformSweepBetaSource ArithmeticUniformContractumSupply ArithmeticFusedOccurrenceCopyStructural ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceBinderAction ArithmeticOccurrenceVariableAction ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyHead
 ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticFusedOccurrenceCopyOutput ArithmeticFusedOccurrenceCopyTreeBuild ArithmeticFusedOccurrenceCopyDeadline
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyRigid.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation head:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation kind:=ArithmeticFusedOccurrenceCopyHead.kind. Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation lam:=(binary TLam).
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation cb:=ArithmeticFusedOccurrenceCopyBetaEdge.tables. Local Abbreviation origins:=ArithmeticFusedOccurrenceCopyBetaEdge.origins. Local Abbreviation routes:=ArithmeticFusedOccurrenceCopyBetaEdge.routes.
Local Abbreviation strict:=ArithmeticFusedOccurrenceCopyOutput.branches. Local Abbreviation kid:=ArithmeticFusedOccurrenceCopyOutput.children.
Local Abbreviation sources:=ArithmeticFusedOccurrenceCopyDeadline.sources. Local Abbreviation leaf:=ArithmeticFusedOccurrenceCopyTreeBuild.leaf_tag.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Definition change G bit t u (E:derives G(Eq t u))(L:derives G(head bit t)):derives G(head bit u).
Proof.
 unfold head in L;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact L];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 pose (mv:=ArithmeticSourceModelWitnesses.under_block 2 G t (ArithmeticFusedOccurrenceCopyHead.point bit(ArithmeticClauseFormula.up 2 t)(Var 1)(Var 0))).
 eapply ArithmeticFusedOccurrenceCopyHead.shape_at;eapply transitivity;[apply symmetry;exact (mv _ E)|apply here].
Defined.
Definition body_lambda G p k x e t b u a (M:derives G(cm p))(C:derives G(move p k x e t b u a))(L:derives G(head true t)):derives G(head true u).
Proof.
 unfold head in L;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact L];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 pose (f:=fun i=>2+i);pose (mv:=ArithmeticSourceModelWitnesses.under_block 2 G t (ArithmeticFusedOccurrenceCopyHead.point true(ArithmeticClauseFormula.up 2 t)(Var 1)(Var 0))).
 pose proof (mv _ M) as mm;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mm;pose proof (mv _ C) as cp;rewrite ArithmeticOccurrenceCopyDescent.move_ren in cp.
 match goal with |-derives ?K _=>eapply (ArithmeticOccurrenceBinderAction.raw K(ren f p)(rn f k)(rn f x)(Var 1)(Var 0)(rn f u)) end;[exact mm| |].
 - eapply ArithmeticFactTransport.transport;[|eapply and_left;exact cp];repeat first[split|exact tt|apply eq_reflexivity|apply here].
 - intros K g y v z more eq shift left right;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren;eapply ArithmeticFusedOccurrenceCopyHead.shape_at;exact eq.
Defined.
Theorem no_query G Q p box (s r:fs)a n t l (M:derives G(cm box))(C:derives G(move box Zero(r 6)(r 7)(r 3)(r 11)(r 9)a))
 (H:derives G(Not(head true(r 9)))):routes G Q p box s r n t l.
Proof.
 intros K f i j mv I J query;pose proof(mv _ H) as reject;unfold Not in reject;cbn [rename_formula] in reject;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in reject.
 pose proof(mv _ M) as mm;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mm;pose proof(mv _ C) as cc;rewrite ArithmeticOccurrenceCopyDescent.move_ren in cc.
 apply and_intro.
 - apply imp_intro,false_elim;eapply imp_elim;[apply under;exact reject|eapply body_lambda;[apply under;exact mm|apply under;exact cc|apply here]].
 - apply imp_intro,imp_intro,false_elim;eapply imp_elim;[do 2 apply under;exact reject|].
   eapply (change _ true (rn f(r 6))(rn f(r 9)));[apply symmetry;eapply and_left;eapply ArithmeticFusedOccurrenceCopyBetaEdge.selected;
   [do 2 apply under;exact mm|do 2 apply under;exact cc|apply under,here]|apply here].
Qed.
Definition impossible_children G Q p b v s (N:derives G Bot):kid G Q p b v s.
Proof. split;[apply false_elim;exact N|destruct b;[exact tt|apply false_elim;exact N]]. Defined.
Definition impossible_strict G Q p d n t l g h (N:derives G Bot):strict G Q p d n t l g h.
Proof. intros K f b v s mv;intros;apply impossible_children;exact (mv _ N). Defined.
Definition leaf_strict G Q p d n t l g h v c (E:derives G(Eq t(unary(leaf v)c))):strict G Q p d n t l g h.
Proof.
 intros K f b a s mv ed en et el eg eh oldl oldr data;pose proof(mv _ E) as e;cbn [rename_formula] in e;rewrite ArithmeticArgumentPruning.unary_rename in e.
 apply impossible_children;pose (none:=transitivity _ _ _ _ et e);destruct b,a,v; (eapply ArithmeticTreeDeductions.unary_distinct;[|exact none];discriminate).
Defined.
Theorem at_leaf G Q p d old s r L C a h v c (F:frame G p old s d r L)(D:derives G(cert(worker p s r d)C a h))
 (E:derives G(Eq(r 9)(unary(leaf v)c))):sources G Q p d s r C a h.
Proof.
 pose (pair:=ArithmeticFusedOccurrenceCopyBetaEdge.inner _ _ _ _ _ _ _ _ _ _ F D);pose (M:=and_left _ _ _ pair);pose (act:=and_right _ _ _ pair).
 assert (flat:derives G(Not(head true(unary(leaf v)c)))) by (destruct v;apply ArithmeticFusedOccurrenceCopyStructural.different;discriminate).
 assert (N:derives G(Not(head true(r 9)))).
 { apply imp_intro;eapply imp_elim;[apply under;exact flat|eapply change;[apply under;exact E|apply here]]. }
 split;[eapply no_query;[exact M|exact act|exact N]|split;[eapply no_query;apply under;first[exact M|exact act|exact N]|eapply leaf_strict;apply under;exact E]].
Qed.
Theorem selected G Q p d old s r L C a h (F:frame G p old s d r L)(D:derives G(cert(worker p s r d)C a h))
 (P:derives G(picked(cb p s r d C)Zero(r 3)))(N:derives G(Not(head true(r 6)))):sources G Q p d s r C a h.
Proof.
 pose (pair:=ArithmeticFusedOccurrenceCopyBetaEdge.inner _ _ _ _ _ _ _ _ _ _ F D);pose (M:=and_left _ _ _ pair);pose (act:=and_right _ _ _ pair).
 pose (same:=ArithmeticFusedOccurrenceCopyBetaEdge.selected _ _ _ _ _ _ _ _ _ M act P).
 assert (flat:derives G(Not(head true(r 9)))) by (apply imp_intro;eapply imp_elim;[apply under;exact N|eapply change;[apply under;eapply and_left;exact same|apply here]]).
 split;[eapply no_query;[exact M|exact act|exact flat]|split;[eapply no_query;apply under;first[exact M|exact act|exact flat]|apply impossible_strict;eapply imp_elim;[apply here|apply under;exact P]]].
Qed.
End ArithmeticFusedOccurrenceCopyRigid.
Print Assumptions ArithmeticFusedOccurrenceCopyRigid.at_leaf.
Print Assumptions ArithmeticFusedOccurrenceCopyRigid.selected.
