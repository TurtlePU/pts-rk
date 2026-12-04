(** The weakening and cut observations share the original taggers and
    offset graph. Full Substitute uses an independent original checker. *)
From PTSrk.SelfConsistency Require Import ArithmeticHornModelSubstitution ArithmeticFormulaActions ArithmeticTermTowerBounds.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptShiftNodes Require Space.
From ManuscriptShiftSchema Require Models.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition bank (e:env):=And(Models.models e)
 (And(model(e 25)(e 26)(Succ(e 25)))(Le(Space.width(e 1)(e 5))(e 25))).
Definition X:=bank Var.
Lemma applied e:subst_formula e X=bank e.
Proof. unfold X,bank;cbn [subst_formula];rewrite Models.applied,ArithmeticHornModelSubstitution.original_model_subst.
 unfold Space.width,Workspace.price,Space.fields;cbn [subst_term];rewrite ArithmeticTermTowerBounds.iterate_subst;
 cbn [subst_term];rewrite !TagPackets.ceiling_sub;reflexivity. Qed.
Lemma moved e f:rename_formula f(bank e)=bank(act f e).
Proof. rewrite <-(applied e),ArithmeticFormulaActions.rename_subst_formula,applied;reflexivity. Qed.
Definition weak G e (T:derives G(bank e)):=and_left _ _ _ T.
Definition raw G e (T:derives G(bank e)):=and_left _ _ _(and_right _ _ _ T).
Definition room G e (T:derives G(bank e)):=and_right _ _ _(and_right _ _ _ T).
Print Assumptions applied.
