(** Bounded quantification over the mark read from a physical certificate. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution
 ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticProjectedRawInput ArithmeticFusedSymbolicVectorClock
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticSourceModelWitnesses.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingViews.
From ManuscriptPassLabels Require CertificateLabels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation act f:=(mapped(rn f)).
Definition scoped U P n h:=fact P(Succ U)Scope[n;h].
Definition action (p:env)n c:=BAll(p 4)(Imp(CertificateLabels.row(sh(p 4))(sh(p 5))(sh c)(Var 0))
 (scoped(sh(p 6))(sh(p 7))(sh n)(Var 0))).
Definition setup(p:env):=And(CertificateLabels.model(p 4)(p 5))
 (And(model(p 3)(p 2)(Succ(p 3)))(And(model(p 6)(p 7)(Succ(p 6)))
 (And(Le(p 0)(p 8))(And(Le(p 4)(p 8))(And(Le(p 3)(p 6))
 (And(Le(ArithmeticScopeCarrier.scope_limit(p 8))(p 6))(Le(it 153(p 8))(p 6)))))))).
Lemma setup_sub p r:subst_formula r(setup p)=setup(mapped(subst_term r)p).
Proof. unfold setup,CertificateLabels.model;cbn [subst_formula];
 rewrite ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst,
 !ArithmeticHornModelSubstitution.original_model_subst,ArithmeticScopeCarrier.scope_limit_subst,
 ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma setup_ren p f:rename_formula f(setup p)=setup(act f p).
Proof. change (setup p)with(setup(mapped(subst_term p)Var));rewrite <-setup_sub,
 ArithmeticFormulaActions.rename_subst_formula,setup_sub;reflexivity. Qed.
Lemma action_sub p n c r:subst_formula r(action p n c)=action(mapped(subst_term r)p)(subst_term r n)(subst_term r c).
Proof. unfold action,BAll,CertificateLabels.row,scoped;cbn[subst_formula];rewrite !fact_subst;
 cbn [map subst_term lift_subst];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma action_ren p n c f:rename_formula f(action p n c)=action(act f p)(rn f n)(rn f c).
Proof. unfold action,BAll,CertificateLabels.row,scoped;cbn[rename_formula];rewrite !fact_rename;
 cbn [map rename_term lift_rename];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Definition schema:=action(fun i=>Var(7+i))(Var 1)(Var 0).
Lemma point p x:ArithmeticFusedSymbolicVectorClock.value 7 schema p x=action p(x 1)(x 0).
Proof. unfold ArithmeticFusedSymbolicVectorClock.value,schema;rewrite action_sub;reflexivity. Qed.
Lemma small:bounded schema.
Proof. apply bounded_all,bounded_imp;apply fact_bounded. Qed.
Lemma put G p n c (make:forall J f,moves G J f->forall h,
 derives J(CertificateLabels.row(rn f(p 4))(rn f(p 5))(rn f c)h)->derives J(scoped(rn f(p 6))(rn f(p 7))(rn f n)h)):
 derives G(action p n c).
Proof. apply all_intro,imp_intro,imp_intro.
 match goal with |-derives (?A::?F::map shift_formula G) _=>
 apply(make _ S (fun Q d=>under _ _ _ (ArithmeticSourceModelWitnesses.under_binder G F Q d))(Var 0)(here _ A))end.
Qed.
Lemma get G p n c h (all:derives G(action p n c))(row:derives G(CertificateLabels.row(p 4)(p 5)c h)):
 derives G(scoped(p 6)(p 7)n h).
Proof.
 pose proof(all_elim _ _ h all)as call;unfold inst,CertificateLabels.row,scoped in call;cbn[subst_formula]in call;
 rewrite !fact_subst in call;cbn[map subst_term replace_zero]in call;rewrite !instantiate_shift_term in call.
 exact(imp_elim _ _ _(imp_elim _ _ _ call(Workspace.field _ _ _ _ _ 1 row))row).
Qed.
Lemma adjust G p n n' c c' (N:derives G(Eq n n'))(C:derives G(Eq c c'))(H:derives G(action p n c)):
 derives G(action p n' c').
Proof. apply put;intros J f m h row;pose proof(m _ H)as I;rewrite action_ren in I.
 eapply two_equal;[exact(m _ N)|apply eq_reflexivity|]. apply(get _ (act f p) _ _ _ I).
 eapply two_equal;[exact(symmetry _ _ _ (m _ C))|apply eq_reflexivity|exact row].
Qed.
