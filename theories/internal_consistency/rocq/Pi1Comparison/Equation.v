(** The elementary expression for the padded EA matrix, including all
    bounded quantifiers of the physical tower test. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool.
From Hw Require Import Theories Syntax Hilbert EAInterpretation ArithmeticSemantics
 HFiniteMarginSemantics HSetSemantics.
From Pi1Reflection Require Equations.
From Pi1Reification Require Cuts.
From Pi1Comparison Require Padding.
Unset Implicit Arguments.

Lemma in_ea p (wf:formula_wf TEA p=true):forall rho,
 predicate_arithmetic_denote rho p <-> formula_denote rho p.
Proof.
 induction p;intro rho;cbn [predicate_arithmetic_denote formula_denote];
 try reflexivity;cbn [formula_wf] in wf.
 - discriminate.
 - destruct n;[reflexivity|discriminate].
 - discriminate.
 - apply andb_true_iff in wf as [l r];rewrite IHp1,IHp2;auto;reflexivity.
 - now rewrite IHp.
 - split;intros all x;apply IHp;auto.
Qed.

Definition expression two n q := Equations.compile(Padding.matrix two n q).
Theorem meaning two n q (bp:bounded q)(wf:formula_wf TPred q=true)(sc:scoped n q=true) rho:
 Equations.value(expression two n q)rho=1%N <-> formula_denote rho(Padding.matrix two n q).
Proof.
 unfold expression;rewrite Equations.equation by now apply Padding.matrix_bounded.
 apply in_ea. destruct(Padding.legal two n q wf sc)as [closed_lang _].
 unfold Padding.sentence in closed_lang.
 revert closed_lang. generalize (Padding.slots two n). intro k;induction k;auto.
Qed.
Print Assumptions meaning.
