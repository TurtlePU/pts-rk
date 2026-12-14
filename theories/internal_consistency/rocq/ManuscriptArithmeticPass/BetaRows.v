(** Both original de Bruijn substitutions at one marked contraction.
    All four raw trees and the context depth are arithmetic parameters. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticExistingRawSubstitution
  ArithmeticRawSubstitutionModelSyntax ArithmeticSubstitutionFunctionality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions
  ArithmeticEquality ArithmeticClauseFormula ArithmeticInductionSyntax ArithmeticDigitSubstitution
  ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments
  ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation sh := shift_term.
Definition original W U := model W U (Succ W).
Definition scoped B S n v := fact S (Succ B) Scope [n;v].
Definition raw W U v t x := fact U (Succ W) Substitute [Zero;v;t;x].
Definition outputs W U v t h b x y := And (raw W U v t x) (raw W U h b y).
Definition exists_outputs W U v t h b := ArithmeticBoundedQuantifierBlocks.exists_block 2 W
  (outputs (ArithmeticClauseFormula.up 2 W) (ArithmeticClauseFormula.up 2 U)
           (ArithmeticClauseFormula.up 2 v) (ArithmeticClauseFormula.up 2 t)
           (ArithmeticClauseFormula.up 2 h) (ArithmeticClauseFormula.up 2 b) (Var 1) (Var 0)).
Definition scoped_inputs B S n v t h b := And (scoped B S n v)
  (And (scoped B S (Succ n) t) (And (scoped B S n h) (scoped B S (Succ n) b))).
Definition ready B S W U := And (original B S)
  (And (original W U) (Le (ArithmeticRawSubstitutionModelSyntax.target B) W)).

Lemma outputs_ren W U v t h b x y f :
  rename_formula f (outputs W U v t h b x y) =
  outputs (rename_term f W) (rename_term f U) (rename_term f v) (rename_term f t)
          (rename_term f h) (rename_term f b) (rename_term f x) (rename_term f y).
Proof. unfold outputs,raw; cbn [rename_formula]; rewrite !fact_rename; reflexivity. Qed.
Lemma outputs_sub W U v t h b x y f :
  subst_formula f (outputs W U v t h b x y) =
  outputs (subst_term f W) (subst_term f U) (subst_term f v) (subst_term f t)
          (subst_term f h) (subst_term f b) (subst_term f x) (subst_term f y).
Proof. unfold outputs,raw; cbn [subst_formula]; rewrite !fact_subst; reflexivity. Qed.
Lemma exists_ren W U v t h b f :
  rename_formula f (exists_outputs W U v t h b) =
  exists_outputs (rename_term f W) (rename_term f U) (rename_term f v) (rename_term f t)
                 (rename_term f h) (rename_term f b).
Proof. unfold exists_outputs; rewrite ArithmeticBoundedClauseSyntax.block_rename,
  outputs_ren,!ArithmeticBoundedClauseSyntax.up_rename; reflexivity. Qed.
Definition store G W U v t h b x y (P : derives G (raw W U v t x))
  (Q : derives G (raw W U h b y)) : derives G (exists_outputs W U v t h b).
Proof.
  apply (ArithmeticWitnessAssignments.witnesses G 2 W _ (fun i=>if Nat.eqb i 0 then y else x)).
  - intros [|i] _; apply ArithmeticDiscreteOrder.reflects;
    [exact (field_bound _ _ _ _ _ 3 Q)|exact (field_bound _ _ _ _ _ 3 P)].
  - rewrite outputs_sub,!ArithmeticLocalAssignments.assign_up.
    apply and_intro; assumption.
Qed.
Lemma raw_ren W U v t x f : rename_formula f (raw W U v t x) =
  raw (rename_term f W) (rename_term f U) (rename_term f v) (rename_term f t) (rename_term f x).
Proof. unfold raw; rewrite fact_rename; reflexivity. Qed.
Lemma join G W U v t h b
  (P : derives G (ArithmeticExistingRawSubstitution.result W U Zero v t))
  (Q : derives G (ArithmeticExistingRawSubstitution.result W U Zero h b)) :
  derives G (exists_outputs W U v t h b).
Proof.
  eapply ex_elim; [exact P|].
  match goal with |- derives (?A :: ?C) _ =>
    pose proof (and_right _ _ _ (here C A)) as L end.
  match type of L with derives ?C _ => change (derives C (raw (sh W) (sh U) (sh v) (sh t) (Var 0))) in L end.
  pose proof (renaming _ _ Datatypes.S L) as LL; rewrite raw_ren in LL.
  pose proof (renaming _ _ Datatypes.S Q) as Q'; rewrite ArithmeticExistingRawSubstitution.result_rename in Q'.
  eapply ex_elim; [apply under; exact Q'|].
  unfold shift_formula; rewrite !exists_ren. eapply store.
  - apply under; exact LL.
  - eapply and_right; apply here.
Qed.
Theorem construct G B S W U n v t h b (M : derives G (ready B S W U))
  (I : derives G (scoped_inputs B S n v t h b)) : derives G (exists_outputs W U v t h b).
Proof.
  apply join; eapply ArithmeticExistingRawSubstitution.construct;
    first [exact (and_left _ _ _ M)|exact (and_left _ _ _ (and_right _ _ _ M))|
    exact (and_right _ _ _ (and_right _ _ _ M))|apply ArithmeticOrderDeductions.zero|
    exact (and_left _ _ _ I)|exact (and_left _ _ _ (and_right _ _ _ I))|
    exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ I)))|
    exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ I)))].
Qed.
Theorem functional G W U v t h b x y z w (M : derives G (original W U))
  (P : derives G (outputs W U v t h b x y)) (Q : derives G (outputs W U v t h b z w)) :
  derives G (And (Eq x z) (Eq y w)).
Proof.
  apply and_intro; eapply ArithmeticSubstitutionFunctionality.substitution_unique;
    [exact M|eapply and_left;exact P|eapply and_left;exact Q|
     exact M|eapply and_right;exact P|eapply and_right;exact Q].
Qed.
Definition total_sentence := ArithmeticQuantifierBlocks.alls 9
  (Imp (ready (Var 8) (Var 7) (Var 6) (Var 5))
  (Imp (scoped_inputs (Var 8) (Var 7) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))
       (exists_outputs (Var 6) (Var 5) (Var 3) (Var 2) (Var 1) (Var 0)))).
Theorem uniform : derives [] total_sentence.
Proof. do 9 apply all_intro; do 2 apply imp_intro; eapply construct; [apply under,here|apply here]. Qed.
