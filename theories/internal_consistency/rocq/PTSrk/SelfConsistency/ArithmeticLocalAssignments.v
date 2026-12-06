(** Instantiate literal clause locals while leaving every ambient parameter
    unchanged. These are syntax identities, not operation tables or axioms. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticEquality ArithmeticFormulaSubstitution
  ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticClauseInvariant
  ArithmeticBoundedBlockSubstitution ArithmeticHornInstanceSyntax ArithmeticGroundHornSyntax ArithmeticFiniteSetActions.
Module ArithmeticLocalAssignments.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticEquality.ArithmeticEquality
  ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticBoundedBlockSubstitution.ArithmeticBoundedBlockSubstitution
  ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Definition assign k (a:nat->term) i:=if i <? k then a i else Var (i-k).
Lemma assign_before k a i : i<k->assign k a i=a i.
Proof. intro H;unfold assign;rewrite (proj2 (Nat.ltb_lt i k) H);reflexivity. Qed.
Lemma assign_after k a i : assign k a (k+i)=Var i.
Proof. unfold assign;rewrite (proj2 (Nat.ltb_ge (k+i) k) ltac:(lia));f_equal;lia. Qed.
Lemma tail_term k a t : subst_term (tail k (assign k a)) t=t.
Proof. rewrite <-(subst_term_identity t) at 2;apply subst_term_ext;intro i;apply assign_after. Qed.
Lemma tail_formula k a A : subst_formula (tail k (assign k a)) A=A.
Proof. rewrite <-(subst_formula_identity A) at 2;apply subst_formula_ext;intro i;apply assign_after. Qed.
Lemma assign_up k a t : subst_term (assign k a) (up k t)=t.
Proof. unfold up;rewrite subst_rename_term;change (subst_term (tail k (assign k a)) t=t);apply tail_term. Qed.
Lemma values_subst ts T n s : subst_formula s (values (predicate T n) ts)=
  values (predicate (subst_term s T) (subst_term s n)) (map (subst_term s) ts).
Proof.
  induction ts as [|t ts IH];[reflexivity|].
  change (subst_formula s (And (inst t (predicate T n)) (values (predicate T n) ts))=
    And (inst (subst_term s t) (predicate (subst_term s T) (subst_term s n)))
      (values (predicate (subst_term s T) (subst_term s n)) (map (subst_term s) ts))).
  rewrite !predicate_inst;cbn [subst_formula];rewrite member_subst,IH;reflexivity.
Qed.
Lemma matrix_assignment c T n t a : subst_formula (assign (local_count c) a) (matrix c T n t)=
  And (Eq (subst_term (assign (local_count c) a) (ArithmeticHornProofs.ArithmeticHornProofs.head c)) t)
    (And (subst_formula (assign (local_count c) a) (tests c))
      (values (predicate T n) (map (subst_term (assign (local_count c) a))
        (ArithmeticHornProofs.ArithmeticHornProofs.premises c)))).
Proof. unfold matrix;cbn [subst_formula];rewrite values_subst,!assign_up;reflexivity. Qed.
End ArithmeticLocalAssignments.
Print Assumptions ArithmeticLocalAssignments.matrix_assignment.
