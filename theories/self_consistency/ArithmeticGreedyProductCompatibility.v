(** Product classifiers joined at a genuine greedy endpoint have common
    domain and codomain reducts, witnessed in the two independent tables
    and at their original two lengths. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticNormalHistorySyntax ArithmeticSourceModelWitnesses ArithmeticGreedyProductProjection ArithmeticGreedyProductFunding.
Module ArithmeticGreedyProductCompatibility.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticGreedyProductProjection.ArithmeticGreedyProductProjection.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation Pi:=(binary TPi).
Definition retarget G V Q n t y z l L (E:derives G (Eq y z)) (H:derives G (hist V Q n t y l L)):derives G (hist V Q n t z l L).
Proof. pose proof (eq_subst G y z (hist (shift_term V) (shift_term Q) (shift_term n) (shift_term t) (Var 0) (shift_term l) (shift_term L))) as T;unfold inst in T;rewrite !ArithmeticNormalHistorySyntax.history_subst in T;cbn [subst_term replace_zero] in T;rewrite !instantiate_shift_term in T;exact (T E H). Defined.
Definition both V Q S T n A B C D a b k l J K U W:=And (hist V Q n A a k J) (And (hist V Q (Succ n) B b k K) (And (hist S T n C a l U) (hist S T (Succ n) D b l W))).
Theorem common G V Q S T n A B C D y z k l X (P:derives G (projected V Q n A B y k)) (R:derives G (projected S T n C D z l)) (E:derives G (Eq y z))
 (use:forall H f a b J K U W,ext G H f->derives H (both (rename_term f V) (rename_term f Q) (rename_term f S) (rename_term f T) (rename_term f n) (rename_term f A) (rename_term f B) (rename_term f C) (rename_term f D) a b (rename_term f k) (rename_term f l) J K U W)->derives H (rename_formula f X)):derives G X.
Proof.
 eapply open_projected;[exact P|]. intros G0 f a b J K m Z;pose proof (m _ R) as rr;rewrite projected_rename in rr;pose proof (m _ E) as ee.
 eapply open_projected;[exact rr|]. intros G1 g c d U W m1 Z1.
 pose proof (m1 _ Z) as Z0;rewrite fields_rename in Z0;pose proof (m1 _ ee) as e.
 pose (h:=fun i=>g (f i));assert (m2:ext G G1 h) by (intros F I;unfold h;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (m1 _ (m _ I))).
 assert (heads:derives G1 (Eq (Pi (rename_term g a) (rename_term g b)) (Pi c d))) by (eapply transitivity;[apply symmetry;eapply and_left;exact Z0|eapply transitivity;[exact e|eapply and_left;exact Z1]]).
 rewrite ArithmeticDomainSyntax.rename_formula_comp;eapply (use G1 h (rename_term g a) (rename_term g b) (rename_term g J) (rename_term g K) U W m2);unfold h,both.
 rewrite <-!(ArithmeticEquality.rename_term_comp _ g f);apply and_intro;[eapply and_left;eapply and_right;exact Z0|]. apply and_intro;[eapply and_right;eapply and_right;exact Z0|].
 apply and_intro;[eapply retarget;[apply symmetry;eapply binary_first;exact heads|eapply and_left;eapply and_right;exact Z1]|eapply retarget;[apply symmetry;eapply binary_second;exact heads|eapply and_right;eapply and_right;exact Z1]].
Qed.
End ArithmeticGreedyProductCompatibility.
Print Assumptions ArithmeticGreedyProductCompatibility.common.
