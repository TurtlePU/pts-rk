(** The label at a physical variable leaf exposes its stored index. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning ArithmeticTreeDeductions ArithmeticCallCongruence.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptPassLabels Require Import CertificateLabels LabelViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Lemma at_leaf G V H c h(M:derives G(CertificateLabels.model V H))(P:derives G(CertificateLabels.row V H(node CVar[c])h)):
 derives G(Eq h(var c)).
Proof.
 eapply(LabelViews.inspect _ _ _ _ _ _ M P);intros k J f t mv cc hh rec;destruct k;rewrite LabelViews.code_ren in cc.
 all:try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact cc];discriminate].
 cbn[rename_formula];unfold var;rewrite ArithmeticArgumentPruning.unary_rename.
 eapply transitivity;[exact(symmetry _ _ _ hh)|]. unfold unary;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
 exact(LabelViews.component _ _ _ 0 (ArithmeticTreeDeductions.unary_injective _ CVar _ _ cc)eq_refl).
Qed.
