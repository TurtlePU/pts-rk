(** Lookup induction keeps one raw and one six-rule table at the same width.
    A lookup contributes the size of its actual classifier, including the
    intermediate classifier in a recursive predecessor row. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticRelativeHornActions
 ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticTermTowerBounds ArithmeticCallArguments
 ArithmeticEquality ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptErasureLifting Require Donor.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation st := subst_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Definition found S H n T := BEx S (erases (shift_term S) (shift_term H) (shift_term n) (shift_term T) (Var 0)).
Lemma found_sub S H n T f : subst_formula f (found S H n T) = found (st f S)(st f H)(st f n)(st f T).
Proof. unfold found,BEx,erases;cbn [subst_formula];rewrite fact_subst;
 cbn [map st lift_subst];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma found_ren S H n T f : rename_formula f (found S H n T) = found (rn f S)(rn f H)(rn f n)(rn f T).
Proof. unfold found,BEx,erases;cbn [rename_formula];rewrite fact_rename;
 cbn [map rn lift_rename];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma put G S H n T y (h:derives G(erases S H n T y)): derives G(found S H n T).
Proof. apply(ex_intro _ _ y);unfold found,inst,erases;cbn[subst_formula];rewrite fact_subst;
 cbn[map st replace_zero];rewrite !ArithmeticEquality.instantiate_shift_term.
 exact(and_intro _ _ _ (Workspace.field _ _ _ _ _ 2 h) h). Qed.
Lemma read_found G S H n T Z (h:derives G(found S H n T))
 (use:forall J f,moves G J f->forall y,derives J(erases(rn f S)(rn f H)(rn f n)(rn f T)y)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact h|];apply(use _ Datatypes.S ltac:(intros A a;apply under,renaming,a) (Var 0));eapply and_right;apply here. Qed.

Definition frame(e:env):=And(model(e 3)(e 4)(Succ(e 3)))(And(TypingProgram.model(e 1)(e 4)(Succ(e 3))(e 2))
 (And(model(e 5)(e 6)(Succ(e 5)))(And(TypingProgram.model(e 5)(e 6)(Succ(e 5))(e 7))
 (And(Le(e 1)(e 0))(And(Le(e 3)(e 0))(Le(it 290(e 0))(e 5))))))).
Lemma frame_sub e f : subst_formula f(frame e)=frame(mapped(st f)e).
Proof. unfold frame,model,TypingProgram.model;cbn[subst_formula];
 rewrite !ArithmeticLeastModelSubstitution.least_subst,!ArithmeticHornModelSubstitution.original_operator_subst,
 !ArithmeticHornModelSubstitution.relative_operator_subst,!ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma frame_ren e f : rename_formula f(frame e)=frame(mapped(rn f)e).
Proof. unfold frame;cbn[rename_formula];rewrite !model_rename,!TypingViews.model_ren,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Section Models.
Variables(G:list formula)(e:env)(F:derives G(frame e)).
Definition old_raw:=and_left _ _ _ F.
Definition old_six:=and_left _ _ _(and_right _ _ _ F).
Definition dst_raw:=and_left _ _ _(and_right _ _ _(and_right _ _ _ F)).
Definition dst_six:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ F))).
Definition prices:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ F))).
Definition v_fit:=and_left _ _ _ prices.
Definition w_fit:=and_left _ _ _(and_right _ _ _ prices).
Definition room:=and_right _ _ _(and_right _ _ _ prices).
End Models.
Definition wfrow V H n D E:=fact H(Succ V)Children[n;D;E].
Definition lookup W R D i T:=fact R(Succ W)Lookup[D;i;T].
Definition goal e n D E i T:=Imp(wfrow(e 1)(e 2)n D E)(Imp(lookup(e 3)(e 4)D i T)(found(e 5)(e 7)n T)).
Definition schema (_:bool):=goal(fun j=>Var(5+j))(Var 4)(Var 0)(Var 1)(Var 2)(Var 3).
Lemma point b e n x:instance 4 schema b e n x=goal e n(x 0)(x 1)(x 2)(x 3).
Proof. unfold instance,schema,goal,wfrow,lookup;cbn[subst_formula];rewrite !fact_subst,found_sub;reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. unfold schema,goal;apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|unfold found;apply bounded_ex;apply fact_bounded]]. Qed.
Lemma read G (b:bool) e d D E i T (F:derives G(frame e))(cell:derives G(at_index(both 4 schema)e d))
 (wf:derives G(wfrow(e 1)(e 2)d D E))(h:derives G(lookup(e 3)(e 4)D i T)):derives G(found(e 5)(e 7)d T).
Proof.
 pose(x:=fun j=>nth j[D;E;i;T]Zero).
 assert(fit:forall j,j<4->derives G(Le(x j)(e 0))).
 { intros [|[|[|[|j]]]] l;try lia;first
 [exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 wf)(v_fit _ _ F))
 |exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2 wf)(v_fit _ _ F))
 |exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 h)(w_fit _ _ F))
 |exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2 h)(w_fit _ _ F))]. }
 pose proof(BoundedWalk.read _ 4 schema b e d x cell fit)as go;rewrite point in go.
 exact(imp_elim _ _ _ (imp_elim _ _ _ go wf)h).
Qed.
