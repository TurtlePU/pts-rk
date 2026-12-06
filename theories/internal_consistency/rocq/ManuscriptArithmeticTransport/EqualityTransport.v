(** Lift bounded transport for a single written contextual beta step to
    all signed equalities. Induction is inside EA on the physical code.
    Both orientations of transitivity reuse its one literal midpoint. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticCallArguments
 ArithmeticCallBounds ArithmeticPairDeductions ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticQuantifierBlocks
 ArithmeticClauseFormula ArithmeticStrongInduction ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticFormulaActions.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptArithmeticTransport Require Import TraceActions PhysicalBudget EquationView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation up:=ArithmeticClauseFormula.up.
Definition steps V H F M:=ArithmeticQuantifierBlocks.alls 4
 (Imp (fact (up 4 H) (Succ (up 4 V)) Context [Var 3;Var 2;Var 1;Var 0])
 (action (up 4 F) (up 4 M) (Var 2) (Var 1) (Var 0))).
Lemma steps_ren V H F M f:rename_formula f (steps V H F M)=steps (rn f V) (rn f H) (rn f F) (rn f M).
Proof. unfold steps;cbn [ArithmeticQuantifierBlocks.alls rename_formula];rewrite fact_rename,action_ren;
 cbn [map rn];unfold up;rewrite !rename_term_comp;reflexivity. Qed.
Lemma apply_step G V H F M n e x y (S:derives G(steps V H F M))
 (D:derives G(fact H (Succ V) Context [n;e;x;y])):derives G(action F M e x y).
Proof.
 pose (a:=fun i=>nth i [y;x;e;n] Zero).
 pose proof (all_assigned 4 _ _ a S) as A;cbn [subst_formula] in A;rewrite fact_subst,action_sub in A;
 cbn [map subst_term] in A;rewrite !ArithmeticLocalAssignments.assign_up in A.
 exact (imp_elim _ _ _ A D).
Qed.
Definition row V H F M e:=ArithmeticBoundedQuantifierBlocks.alls 3 V
 (Imp (fact (up 3 H) (Succ (up 3 V)) Tree [Var 2;up 3 e;Var 1;Var 0])
      (action (up 3 F) (up 3 M) (up 3 e) (Var 1) (Var 0))).
Definition property V H F M:=row (sh V) (sh H) (sh F) (sh M) (Var 0).
Definition prior V H F M e:=ArithmeticInductionSyntax.before (property V H F M) e.
Lemma row_ren V H F M e f:rename_formula f(row V H F M e)=row (rn f V)(rn f H)(rn f F)(rn f M)(rn f e).
Proof. unfold row;rewrite ArithmeticBoundedClauseSyntax.all_block_rename;cbn [rename_formula];rewrite fact_rename,action_ren;
 cbn [map rn];rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma row_sub V H F M e f:subst_formula f(row V H F M e)=
 row (subst_term f V)(subst_term f H)(subst_term f F)(subst_term f M)(subst_term f e).
Proof. unfold row;rewrite ArithmeticUniversalBlocks.block_subst;cbn [subst_formula];rewrite fact_subst,action_sub;
 cbn [map subst_term];rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma at_term V H F M e:inst e (property V H F M)=row V H F M e.
Proof. unfold inst,property;rewrite row_sub,!instantiate_shift_term;reflexivity. Qed.
Lemma prop_ren V H F M f:rename_formula (lift_rename f)(property V H F M)=property (rn f V)(rn f H)(rn f F)(rn f M).
Proof. unfold property;rewrite row_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma prior_ren V H F M e f:rename_formula f(prior V H F M e)=prior (rn f V)(rn f H)(rn f F)(rn f M)(rn f e).
Proof. unfold prior;rewrite ArithmeticInductionSyntax.before_rename,prop_ren;reflexivity. Qed.
Lemma small V H F M e:bounded(row V H F M e).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[apply fact_bounded|apply TraceActions.small]. Qed.
Lemma read G V H F M e n x y (I:derives G(row V H F M e)) (A:derives G(fact H (Succ V) Tree [n;e;x;y])):
 derives G (action F M e x y).
Proof.
 pose (a:=fun i=>nth i [y;x;n] Zero).
 assert (B:forall i,i<3->derives G(Le (a i) V)).
 { intros [|[|[|i]]] l;try lia;eapply ArithmeticDiscreteOrder.reflects;
   first [exact (field_bound _ _ _ _ _ 3 A)|exact (field_bound _ _ _ _ _ 2 A)|exact (field_bound _ _ _ _ _ 0 A)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 3 G _ _ a B I) as S;cbn [subst_formula] in S;
 rewrite fact_subst,action_sub in S;cbn [map subst_term] in S;rewrite !ArithmeticLocalAssignments.assign_up in S.
 exact (imp_elim _ _ _ S A).
Qed.
Lemma recurse G V H F M e p n x y (I:derives G(prior V H F M e))
 (lt:derives G(Le (Succ p) e)) (A:derives G(fact H (Succ V) Tree [n;p;x;y])): derives G(action F M p x y).
Proof.
 pose proof (ArithmeticPrefixRules.use_row _ _ _ _ I lt) as P;rewrite at_term in P;eapply read;eassumption.
Qed.
Local Ltac field D i := let E:=fresh in pose proof (D i) as E;cbn [EquationProgram.fields nth] in E;exact E.

Lemma step G V R m H F M e n x y (model:derives G(TypingProgram.model V R m H))
 (grow:derives G(monotonic F M)) (beta:derives G(steps V H F M)) (I:derives G(prior V H F M e))
 (A:derives G(fact H (Succ V) Tree [n;e;x;y])):derives G(action F M e x y).
Proof.
 eapply (EquationView.inspect _ _ _ _ _ _ _ _ _ _ model A).
 intros k K;destruct k;cbn in K;try solve [exfalso;intuition discriminate].
 all:intros J f a mv D C;rewrite action_ren; eapply congruent;[field D 1|field D 2|field D 3|].
 all:pose proof (mv _ grow) as growth;rewrite mono_ren in growth.
 - apply TraceActions.identity,growth.
 - pose proof (mv _ beta) as base;rewrite steps_ren in base.
   eapply pad;[exact growth|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|].
   eapply apply_step;[exact base|exact (C 0 _ _ eq_refl)].
 - pose proof (mv _ I) as ih;rewrite prior_ren in ih.
   eapply pad;[exact growth|apply ArithmeticCallBounds.forget_successor,PhysicalBudget.symmetry_child|].
   apply flip;eapply recurse;[exact ih|eapply PhysicalBudget.symmetry_child_bound;field D 1|exact (C 0 _ _ eq_refl)].
 - pose proof (mv _ I) as ih;rewrite prior_ren in ih.
   pose proof (PhysicalBudget.signed_children J (a 1) (a 2)) as mass.
   assert (bound:derives J(Le (Succ (Add (a 1) (a 2))) (rn f e))).
   { eapply ArithmeticOrderDeductions.right_equality;[field D 1|exact mass]. }
   destruct (PhysicalBudget.two _ _ _ _ bound) as [left right].
   eapply TraceActions.compose;[exact growth|exact mass|eapply recurse;[exact ih|exact left|exact (C 0 _ _ eq_refl)]|
    eapply recurse;[exact ih|exact right|exact (C 1 _ _ eq_refl)]].
Qed.
Lemma advance G V R m H F M e (model:derives G(TypingProgram.model V R m H))
 (grow:derives G(monotonic F M)) (beta:derives G(steps V H F M)) (I:derives G(prior V H F M e)):
 derives G(row V H F M e).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 3 V _ _ model) as z;unfold ArithmeticQuantifierBlocks.raise in z;rewrite TypingViews.model_ren in z.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 3 V _ _ grow) as g;unfold ArithmeticQuantifierBlocks.raise in g;rewrite mono_ren in g.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 3 V _ _ beta) as b;unfold ArithmeticQuantifierBlocks.raise in b;rewrite steps_ren in b.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 3 V _ _ I) as i;unfold ArithmeticQuantifierBlocks.raise in i;rewrite prior_ren in i.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply step;[apply under;exact z|apply under;exact g|apply under;exact b|apply under;exact i|apply here].
Qed.
Theorem all_equalities G V R m H F M (model:derives G(TypingProgram.model V R m H))
 (grow:derives G(monotonic F M)) (beta:derives G(steps V H F M)):
 derives G(All (property V H F M)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply small|].
 pose proof (renaming _ _ S model) as z;rewrite TypingViews.model_ren in z.
 pose proof (renaming _ _ S grow) as g;rewrite mono_ren in g.
 pose proof (renaming _ _ S beta) as b;rewrite steps_ren in b.
 apply all_intro,imp_intro;eapply advance;[apply under;exact z|apply under;exact g|apply under;exact b|].
 unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite prop_ren;apply here.
Qed.
Theorem transfer G V R m H F M n e x y (model:derives G(TypingProgram.model V R m H))
 (grow:derives G(monotonic F M)) (beta:derives G(steps V H F M))
 (A:derives G(fact H (Succ V) Tree [n;e;x;y])):derives G(action F M e x y).
Proof.
 pose proof (all_elim _ _ e (all_equalities _ _ _ _ _ _ _ model grow beta)) as E;rewrite at_term in E;eapply read;eassumption.
Qed.
Print Assumptions all_equalities.
Print Assumptions transfer.
