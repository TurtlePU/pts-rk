(** Project a genuine substitution through an annotated lambda: the body
    receives the actual shifted replacement at successor cutoff, carrying the
    same replacement stamp. The annotation receives the original action. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticCallSyntax ArithmeticFactTransport ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexProgram ArithmeticSubstitutionNodeView ArithmeticOccurrenceCopyDescent ArithmeticStampCopyViews ArithmeticStampCopyProgram ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticOccurrenceBinderAction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation models:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation sub:=ArithmeticOccurrenceCopyDescent.subterm.
Definition raised (p:fs) x y:=ArithmeticCheckerFacts.fact (p 1)(Succ(p 0)) Shift [Zero;x;y].
Lemma raised_ren p x y g:rename_formula g (raised p x y)=raised (rs g p)(rn g x)(rn g y).
Proof. unfold raised;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Definition images p k x e A t l r y v b c x':=And (raised p x x')(And (move p k x e A l y b)(move p (Succ k) x' e t r v c)).
Definition raw G p k x A t u Z (M:derives G (models p))(S:derives G (sub p k x (lam A t) u))
 (go:forall K g y v x',ext G K g->derives K (Eq (rn g u)(lam y v))->derives K (raised (rs g p)(rn g x) x')->derives K (sub (rs g p)(rn g k)(rn g x)(rn g A) y)->derives K (sub (rs g p)(Succ(rn g k)) x'(rn g t) v)->derives K (rename_formula g Z)):derives G Z.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (ArithmeticSubstitutionNodeView.node_view G LamNode (p 0)(p 1) k x A t u (and_left _ _ _ M) S)].
 eapply (go _ (fun i=>3+i)(Var 2)(Var 1)(Var 0)(ArithmeticSourceModelWitnesses.under_block 3 G _ _));[eapply and_left|eapply and_left;eapply and_right|eapply and_left;do 2 eapply and_right|do 3 eapply and_right];apply here.
Defined.
Theorem children G p k x e A t l r j d u a Z (M:derives G (models p))(S:derives G (move p k x e (lam A t)(bind j d l r) u a))
 (go:forall K g y v b c x',ext G K g->derives K (Eq (rn g u)(lam y v))->derives K (Eq (rn g a)(bind (rn g j)(rn g d)b c))->derives K (images (rs g p)(rn g k)(rn g x)(rn g e)(rn g A)(rn g t)(rn g l)(rn g r)y v b c x')->derives K (rename_formula g Z)):derives G Z.
Proof.
 eapply (raw G p k x A t u Z M (and_left _ _ _ S));intros J g y v x' m E SH LA RT.
 pose proof (m _ M) as mm;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mm;pose proof (m _ S) as ss;rewrite ArithmeticOccurrenceCopyDescent.move_ren,binary_rename in ss;unfold bind in ss;rewrite !ArithmeticCallSyntax.pair_rename in ss.
 eapply (ArithmeticStampCopyViews.binder J (rn g(p 2))(rn g(p 3))(rn g(p 0))(rn g(p 1))(rn g e)(rn g k)(rn g A)(rn g t)(rn g l)(rn g r)(rn g j)(rn g d) true (rn g a));[eapply and_right;exact mm|eapply and_right;exact ss|].
 intros K z b c mv eq left right;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (go K _ (rn z y)(rn z v) b c (rn z x')(ArithmeticRankedOccurrenceInduction.compose G J K g z m mv));[pose proof (mv _ E) as eu;cbn [rename_formula] in eu;rewrite rename_term_comp,binary_rename in eu;exact eu|rewrite !rename_term_comp in eq;exact eq|].
 apply and_intro;[pose proof (mv _ SH) as sh;rewrite raised_ren in sh;unfold raised,rs in sh;cbn beta in sh;rewrite !rename_term_comp in sh;exact sh|].
 apply and_intro;apply and_intro.
 - pose proof (mv _ LA) as row;unfold sub in row;rewrite ArithmeticCheckerFacts.fact_rename in row;unfold rs in row;cbn [map rename_term] in row;rewrite !rename_term_comp in row;exact row.
 - unfold rs in left;rewrite !rename_term_comp in left;exact left.
 - pose proof (mv _ RT) as row;unfold sub in row;rewrite ArithmeticCheckerFacts.fact_rename in row;unfold rs in row;cbn [map rename_term] in row;rewrite !rename_term_comp in row;exact row.
 - unfold rs in right;cbn [rename_term] in right;rewrite !rename_term_comp in right;exact right.
Qed.
End ArithmeticOccurrenceBinderAction.
Print Assumptions ArithmeticOccurrenceBinderAction.children.
