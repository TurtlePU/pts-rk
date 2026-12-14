(** The lifted replacement scope returns to the same compact donor at every
    binder. One increase of the numeral depth pays a square of the old code. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticScopePolynomialRecovery ArithmeticShiftOutputScope ArithmeticShiftPolynomial
 ArithmeticExistingRawSubstitution ArithmeticModelCarrier ArithmeticSubstitutionScope ArithmeticCallSyntax ArithmeticCallArguments
 ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticTermTowerBounds
 ArithmeticSuccessorDeductions ArithmeticPairSquaring ArithmeticEquality ArithmeticSubstitutionFunctionality ArithmeticShiftFunctionality.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptSignedSubstitution Require Export Frame.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition cut e k z x y:=fact(e 7)(Succ(e 6))Substitute[k;z;x;y].
Definition active e n k z:=And(Le k n)(And(sc(e 4)(e 5)n z)(Le z(credit e n))).
Lemma active_ren e n k z f:rename_formula f(active e n k z)=active(RoundLogic.mapped(rn f)e)(rn f n)(rn f k)(rn f z).
Proof. unfold active,credit,sc;cbn[rename_formula];rewrite fact_rename;reflexivity. Qed.
Lemma active_sub e n k z f:subst_formula f(active e n k z)=active(RoundLogic.mapped(subst_term f)e)(subst_term f n)(subst_term f k)(subst_term f z).
Proof. unfold active,credit,sc;cbn[subst_formula];rewrite fact_subst;reflexivity. Qed.
Lemma donor G e (F:derives G(setup e)):derives G(raw(e 4)(e 5)).
Proof. exact(and_left _ _ _(and_right _ _ _(get _ _ old F))). Qed.
Lemma into_cuts G e op xs(F:derives G(setup e))(D:derives G(fact(e 5)(Succ(e 4))op xs)):derives G(fact(e 7)(Succ(e 6))op xs).
Proof. exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (get _ _ compact_cuts F)(donor _ _ F)(get _ _ cuts F)D). Qed.
Lemma into_raw G e op xs(F:derives G(setup e))(D:derives G(fact(e 7)(Succ(e 6))op xs)):derives G(fact(e 9)(Succ(e 8))op xs).
Proof. exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (get _ _ cuts_raw F)(get _ _ cuts F)(get _ _ receiver F)D). Qed.
Lemma recover G e n u X S(F:derives G(setup e))(M:derives G(raw X S))(N:derives G(Le n(domain e)))
 (U:derives G(Le u(domain e)))(r:derives G(sc X S n u)):derives G(sc(e 4)(e 5)n u).
Proof. pose(v:=fun i=>nth i[n;u]Zero).
 pose proof(Workspace.pay G (ArithmeticScopePolynomialRecovery.capacity(invoke Scope[Var 0;Var 1]))v(domain e)
 ltac:(vm_compute;lia) ltac:(intros [|[|i]];first[exact N|exact U|destruct i;apply zero])) as addr.
 rewrite ArithmeticScopePolynomialRecovery.capacity_subst,ArithmeticCallSyntax.invoke_subst in addr.
 eapply ArithmeticScopePolynomialRecovery.recover;[exact M|exact(donor _ _ F)|eapply transitive;[exact addr|exact(get _ _ scope_bank F)]|exact r|apply reflexive]. Qed.
Lemma bound_depth G e n(N:derives G(Le n(Succ(e 0)))):derives G(Le n(domain e)).
Proof. eapply transitive;[exact N|]. eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply(ArithmeticTermTowerBounds.increasing 2)]. Qed.
Lemma deeper G e n k z u(F:derives G(setup e))(a:derives G(active e n k z))(N:derives G(Le n(e 0)))
 (link:derives G(fact(e 7)(Succ(e 6))Shift[Zero;z;u])):derives G(active e(Succ n)(Succ k)u).
Proof.
 pose(sc0:=and_left _ _ _(and_right _ _ _ a)).
 pose(sq:=ArithmeticShiftPolynomial.bound _ _ _ _ _ _ (get _ _ cuts F)link).
 assert(size:derives G(Le u(credit e(Succ n)))).
 { unfold credit;eapply right_equality;[unfold Double.ceiling;do 2 apply exponential;apply symmetry,arithmetic,addition_successor|].
   eapply transitive;[exact sq|apply Double.product;exact(and_right _ _ _(and_right _ _ _ a))]. }
 pose(n0:=ArithmeticSuccessorDeductions.successor_monotone _ _ _ N).
 apply and_intro;[apply ArithmeticSuccessorDeductions.successor_monotone;exact(and_left _ _ _ a)|apply and_intro;[|exact size]].
 eapply(recover _ _ _ _ _ _ F(get _ _ cuts F)(bound_depth _ _ _ n0)).
 - eapply transitive;[exact size|apply Double.mono,ArithmeticAdditionOrder.right_monotone,n0].
 - exact(ArithmeticShiftOutputScope.output_scope _ _ _ _ _ _ _ _ _ (donor _ _ F)(get _ _ cuts F)(get _ _ scope_lift F)(zero _ _)sc0 link).
Qed.
Lemma after G e n k z t u(F:derives G(setup e))(A:derives G(active e n k z))(S:derives G(sc(e 4)(e 5)(Succ n)t))(R:derives G(cut e k z t u)):
 derives G(sc(e 8)(e 9)n u).
Proof. eapply ArithmeticSubstitutionScope.scope_substitute;[exact(get _ _ scope_cut F)|exact(get _ _ cuts F)|exact(get _ _ receiver F)|
 exact(and_left _ _ _ A)|exact(into_cuts _ _ _ _ F S)|exact(into_raw _ _ _ _ F(into_cuts _ _ _ _ F(and_left _ _ _(and_right _ _ _ A))))|exact R]. Qed.
Lemma compute G e n k z t Z(F:derives G(setup e))(A:derives G(active e n k z))(S:derives G(sc(e 4)(e 5)(Succ n)t))
 (go:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall y,
 derives J(cut(RoundLogic.mapped(rn f)e)(rn f k)(rn f z)(rn f t)y)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact(ArithmeticExistingRawSubstitution.construct G _ _ _ _ n k z t
 (donor _ _ F)(get _ _ cuts F)(get _ _ totality F)(and_left _ _ _(and_right _ _ _ A))S(and_left _ _ _ A))|].
 match goal with |-derives (?B::_) _=>apply(go _ Datatypes.S (ArithmeticSourceModelWitnesses.under_binder G B)(Var 0));exact(and_right _ _ _(here _ B)) end.
Qed.
