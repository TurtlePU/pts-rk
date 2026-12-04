(** The bounded induction row quantifies the depths independently. A depth
    constrains which rows exist; it does not enter the resulting raw syntax. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticFormulaActions ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticCallArguments
 ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticQuantifierBlocks
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticDigitSubstitution ArithmeticSuccessorDeductions.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation up := ArithmeticClauseFormula.up.
Definition row V H t := ArithmeticBoundedQuantifierBlocks.alls 4 V
 (Imp (erases (up 4 V) (up 4 H) (Var 3) (up 4 t) (Var 1))
 (Imp (erases (up 4 V) (up 4 H) (Var 2) (up 4 t) (Var 0)) (Eq (Var 1) (Var 0)))).
Definition property V H := row (shift_term V) (shift_term H) (Var 0).
Definition prior V H t := ArithmeticInductionSyntax.before (property V H) t.
Lemma row_sub V H t f : subst_formula f (row V H t)=row (subst_term f V) (subst_term f H) (subst_term f t).
Proof. unfold row,erases;rewrite ArithmeticUniversalBlocks.block_subst;cbn [subst_formula];rewrite !fact_subst;
 cbn [map subst_term];rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma row_ren V H t f : rename_formula f (row V H t)=row (rn f V) (rn f H) (rn f t).
Proof. unfold row,erases;rewrite ArithmeticBoundedClauseSyntax.all_block_rename;cbn [rename_formula];rewrite !fact_rename;
 cbn [map rename_term];rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma at_term V H t : inst t (property V H)=row V H t.
Proof. unfold inst,property;rewrite row_sub,!instantiate_shift_term;reflexivity. Qed.
Lemma prop_ren V H f : rename_formula (lift_rename f) (property V H)=property (rn f V) (rn f H).
Proof. unfold property;rewrite row_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma prior_ren V H t f : rename_formula f (prior V H t)=prior (rn f V) (rn f H) (rn f t).
Proof. unfold prior;rewrite ArithmeticInductionSyntax.before_rename,prop_ren;reflexivity. Qed.
Lemma small V H t : bounded (row V H t).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded;repeat apply bounded_imp;first [apply fact_bounded|constructor]. Qed.
Lemma read G V H t n m x y (A:derives G(row V H t))
 (P:derives G(erases V H n t x)) (Q:derives G(erases V H m t y)) : derives G(Eq x y).
Proof.
 pose (a:=fun i=>nth i [y;x;m;n] Zero).
 assert (B:forall i,i<4->derives G(Le (a i) V)).
 { intros [|[|[|[|i]]]] l;try lia;apply ArithmeticDiscreteOrder.reflects;
   first [exact (field_bound _ _ _ _ _ 2 P)|exact (field_bound _ _ _ _ _ 2 Q)|
          exact (field_bound _ _ _ _ _ 0 P)|exact (field_bound _ _ _ _ _ 0 Q)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 4 G _ _ a B A) as F.
 unfold erases in F;cbn [subst_formula] in F;rewrite !fact_subst in F;
 cbn [map subst_term] in F;rewrite !ArithmeticLocalAssignments.assign_up in F.
 exact (imp_elim _ _ _ (imp_elim _ _ _ F P) Q).
Qed.
Lemma child G V H t c d n m x y (I:derives G(prior V H t))
 (lt:derives G(Le (Succ c) t)) (E:derives G(Eq c d))
 (P:derives G(erases V H n c x)) (Q:derives G(erases V H m d y)) : derives G(Eq x y).
Proof.
 pose proof (ArithmeticPrefixRules.use_row _ _ _ _ I lt) as A;rewrite at_term in A.
 eapply read;[exact A|exact P|eapply transport_input;[apply eq_reflexivity|apply symmetry;exact E|exact Q]].
Qed.
