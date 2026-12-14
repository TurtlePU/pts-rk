(** The literal substitution for a selected variable-headed application.
    Both the new argument and its decoration come from the parent copy. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticCallCongruence
 ArithmeticRankedRedexProgram ArithmeticStampCopyViews ArithmeticSubstitutionVariableValues ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceVariableAction
 ArithmeticOccurrenceApplicationImages ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSymbolicSelectedCopy.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp). Local Abbreviation var:=(unary TVar). Local Abbreviation mark:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation models:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation num:=ArithmeticOccurrenceVariableAction.num.
Definition variable G P k c U e l y b (M:derives G (models P))(N:derives G (num P c k))(C:derives G (cp P k U e (var c) l y b)):
 derives G (And (Eq y U)(Eq b e)).
Proof.
 apply and_intro;[exact (ArithmeticSubstitutionVariableValues.selected_value G (P 0)(P 1) k U c y (and_left _ _ _ M) N (and_left _ _ _ C))|].
 apply symmetry;exact (ArithmeticStampCopyViews.selected_variable G (P 2)(P 3)(P 0)(P 1)(P 0)(P 1) e k c l b
 (and_left _ _ _ M)(and_left _ _ _ M)(and_right _ _ _ M)(and_right _ _ _ C) N).
Defined.
Definition image (P:fs) k U e x xl j t tag y b:=And (Eq t (app U y))(And (Eq tag (mark j e b))(cp P k U e x xl y b)).
Lemma image_ren P k U e x xl j t tag y b f:rename_formula f (image P k U e x xl j t tag y b)=
 image (ren f P)(rn f k)(rn f U)(rn f e)(rn f x)(rn f xl)(rn f j)(rn f t)(rn f tag)(rn f y)(rn f b).
Proof. unfold image,mark;cbn [rename_formula];rewrite ArithmeticOccurrenceCopyDescent.move_ren,binary_rename,!ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Theorem application G P k c U e x l xl j t tag F
 (M:derives G (models P))(N:derives G (num P c k))(C:derives G (cp P k U e (app(var c)x)(mark j l xl)t tag))
 (go:forall J f y b,ext G J f->derives J (image (ren f P)(rn f k)(rn f U)(rn f e)(rn f x)(rn f xl)(rn f j)(rn f t)(rn f tag)y b)->
 derives J (rename_formula f F)):derives G F.
Proof.
 eapply (ArithmeticOccurrenceApplicationImages.children G P k U e (var c)x l xl j t tag);[exact M|exact C|].
 intros J f z y a b mv raw stamp lhs rhs;rewrite ArithmeticArgumentPruning.unary_rename in lhs.
 pose proof (mv _ M) as mm;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mm.
 pose proof (mv _ N) as nn;unfold num in nn;rewrite ArithmeticCheckerFacts.fact_rename in nn.
 pose (same:=variable J (ren f P)(rn f k)(rn f c)(rn f U)(rn f e)(rn f l) z a mm nn lhs).
 eapply (go J f y b mv);apply and_intro;[eapply transitivity;[exact raw|apply binary_equal;[eapply and_left;exact same|apply eq_reflexivity]]|].
 apply and_intro;[eapply transitivity;[exact stamp|apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal;[eapply and_right;exact same|apply eq_reflexivity]]]|exact rhs].
Qed.
End ArithmeticFusedSymbolicSelectedCopy.
Print Assumptions ArithmeticFusedSymbolicSelectedCopy.application.
