(** Inspect the actual processed operator, with both signed substitutions
    taken from the original service attached to the degree-pass model. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticEquality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticBinaryConstructors.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows RawViews Workspace.
From ManuscriptPassSize Require PassMass.
From ManuscriptFixedPass Require Export MeasureViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation rn:=rename_term.
Lemma selected G p k a tag i j (op:operation k=Children)(M:derives G(models p))
 (J:derives G(Le(Succ Zero)j))(mass:derives G(Le(PassMass.parent i j)(p 0)))
 (fit:derives G(Le(pair_field tag 5(project a k))(p 0)))
 (F:derives G(result p(pair_field tag 1(project a k))i))
 (U:derives G(result p(pair_field tag 3(project a k))j))
 (old:outcome_rows G (p 3)(Succ(p 2))(original k a)):
 derives G(result p(pair_field tag 5(project a k))(PassMass.parent i j)).
Proof.
 destruct k;try discriminate;try destruct k;destruct tag;
 cbn [pair_field choose project stay link_args nth] in *;
 first [exact(Measures.node _ _ ArithmeticBinaryConstructors.AppNode _ _ _ _ M J mass fit F U)|
 eapply Measures.fire;[exact M|exact mass|exact F|exact U|first [exact(old 3 _ _ eq_refl)|exact(old 4 _ _ eq_refl)]]].
Qed.
Lemma run G p tag d s h u v x y c i j (M:derives G(models p))
 (J:derives G(Le(Succ Zero)j))(mass:derives G(Le(PassMass.parent i j)(p 0)))
 (F:derives G(result p(choose tag s h)i))(U:derives G(result p(choose tag u v)j))
 (L:derives G(link(p 0)(p 1)d s h u v x y c)):derives G(result p(choose tag x y)(PassMass.parent i j)).
Proof.
 assert(fit:derives G(Le(choose tag x y)(p 0)))by(destruct tag;[exact(field _ _ _ _ _ 5 L)|exact(field _ _ _ _ _ 6 L)]).
 eapply(inspect _ (p 0)(p 2)(p 3)(p 1) Children _ _ ltac:(part M) L).
 intros k ok op K f a m eq guard rec ext.
 assert(E:forall z,derives K(Eq(pair_field tag z(project a k))(rn f(pair_field tag z(link_args d s h u v x y c))))).
 { intro z;unfold pair_field;rewrite choose_ren;apply choice_eq;apply eq. }
 pose proof(m _ M)as mm;rewrite models_ren in mm.
 pose proof(m _ F)as ff;rewrite result_ren in ff.
 pose proof(m _ U)as uu;rewrite result_ren in uu.
 rewrite result_ren;eapply result_copy;[exact(E 5)|].
 eapply selected;[exact op|exact mm|exact(m _ J)|exact(m _ mass)| | | |exact ext].
 - eapply left_equality;[apply symmetry;exact(E 5)|exact(m _ fit)].
 - eapply result_copy;[apply symmetry;exact(E 1)|exact ff].
 - eapply result_copy;[apply symmetry;exact(E 3)|exact uu].
Qed.
Print Assumptions run.
