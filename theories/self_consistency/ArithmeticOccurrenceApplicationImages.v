(** Invert one genuine application copy, choosing its two raw images and
    two copied decorations together. The caller need only name its input. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticCallSyntax ArithmeticFactTransport ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexProgram ArithmeticSubstitutionNodeView ArithmeticOccurrenceCopyDescent ArithmeticStampCopyViews ArithmeticStampCopyProgram ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticOccurrenceApplicationImages.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp).
Local Abbreviation mark:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation models:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation sub:=ArithmeticOccurrenceCopyDescent.subterm.
Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.sublabel.
Definition transport G p k e h t l u a t' u' a' (T:derives G (Eq t t'))(U:derives G (Eq u u'))(A:derives G (Eq a a'))(M:derives G (move p k e h t l u a)):derives G (move p k e h t' l u' a').
Proof.
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact M]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact M]];repeat first [split|exact T|exact U|exact A|exact tt|apply eq_reflexivity].
Defined.
Definition raw G p k e f x u Z (M:derives G (models p))(S:derives G (sub p k e (app f x) u))
 (go:forall J g y v,ext G J g->derives J (Eq (rn g u)(app y v))->derives J (rename_formula g Z)):derives G Z.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (ArithmeticSubstitutionNodeView.node_view G AppNode (p 0)(p 1) k e f x u (and_left _ _ _ M) S)].
 eapply (go _ (fun i=>3+i)(Var 2)(Var 1)(ArithmeticSourceModelWitnesses.under_block 3 G _ _));eapply and_left;apply here.
Defined.
Definition shapes G p k e h f x l r j u a Z (M:derives G (models p))(S:derives G (move p k e h (app f x)(mark j l r) u a))
 (go:forall K g y v b c,ext G K g->derives K (Eq (rn g u)(app y v))->derives K (Eq (rn g a)(mark (rn g j) b c))->derives K (rename_formula g Z)):derives G Z.
Proof.
 eapply (raw G p k e f x u Z M (and_left _ _ _ S));intros J g y v m E.
 pose proof (m _ M) as mm;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mm;pose proof (m _ S) as ss;rewrite ArithmeticOccurrenceCopyDescent.move_ren,binary_rename in ss;unfold mark in ss;rewrite !ArithmeticCallSyntax.pair_rename in ss.
 eapply (ArithmeticStampCopyViews.application J (rn g(p 2))(rn g(p 3))(rn g(p 0))(rn g(p 1))(rn g h)(rn g k)(rn g f)(rn g x)(rn g l)(rn g r)(rn g j)(rn g a));[eapply and_right;exact mm|eapply and_right;exact ss|].
 intros K z b c mv el left right;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (go K _ (rn z y)(rn z v) b c (ArithmeticRankedOccurrenceInduction.compose G J K g z m mv));[pose proof (mv _ E) as eu;cbn [rename_formula] in eu;rewrite rename_term_comp,binary_rename in eu;exact eu|rewrite !rename_term_comp in el;exact el].
Defined.
Theorem children G p k e h f x l r j u a Z (M:derives G (models p))(S:derives G (move p k e h (app f x)(mark j l r) u a))
 (go:forall K g y v b c,ext G K g->derives K (Eq (rn g u)(app y v))->derives K (Eq (rn g a)(mark (rn g j) b c))->
 derives K (move (rs g p)(rn g k)(rn g e)(rn g h)(rn g f)(rn g l) y b)->derives K (move (rs g p)(rn g k)(rn g e)(rn g h)(rn g x)(rn g r) v c)->derives K (rename_formula g Z)):derives G Z.
Proof.
 eapply (shapes G p k e h f x l r j u a Z M S);intros K g y v b c m E L.
 pose proof (m _ M) as mm;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mm;pose proof (m _ S) as ss;rewrite ArithmeticOccurrenceCopyDescent.move_ren,binary_rename in ss;unfold mark in ss;rewrite !ArithmeticCallSyntax.pair_rename in ss.
 pose proof (transport K (rs g p)(rn g k)(rn g e)(rn g h) _ _ _ _ _ _ _ (eq_reflexivity K _) E L ss) as pp.
 pose proof (ArithmeticOccurrenceCopyDescent.application K (rs g p)(rn g k)(rn g e)(rn g h)(rn g f)(rn g x)(rn g l)(rn g r)(rn g j) y v b c (rn g j) mm pp) as out.
 eapply (go K g y v b c m E L);[eapply and_left;eapply and_right;exact out|do 2 eapply and_right;exact out].
Qed.
End ArithmeticOccurrenceApplicationImages.
Print Assumptions ArithmeticOccurrenceApplicationImages.children.
