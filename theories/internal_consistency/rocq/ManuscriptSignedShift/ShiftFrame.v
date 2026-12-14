(** The original, scoped, shifted, and substitution tables are fixed throughout
    the walk. The receiving six-rule table reads its syntax from the last one. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Export StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticEquality
 ArithmeticTermTowerBounds ArithmeticRawSubstitutionModelSyntax ArithmeticScopeCarrier ArithmeticShiftEnvelopes
 ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticFormulaActions ArithmeticModelCarrier ArithmeticPairSquaring ArithmeticShiftPolynomial ArithmeticDiscreteOrder ArithmeticCallBounds.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require Import RoundLogic.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Definition raw B R op xs:=fact R(Succ B)op xs.
Definition graph B R k t v:=raw B R Shift[k;t;v].
Definition scope B R n t:=raw B R Scope[n;t].
Definition sub B R u b t:=raw B R Substitute[Zero;u;b;t].
Definition bound:=ArithmeticPairSquaring.square.
Definition regs V:=bound(Succ V).
(** [source six width/table, source raw width/table, intermediate scope
    width/table, shifted width/table, destination raw width/table, destination
    six width/table]. *)
Definition models (a:env):=And(TypingProgram.model(a 0)(a 3)(Succ(a 2))(a 1))
 (And(model(a 2)(a 3)(Succ(a 2)))(And(model(a 4)(a 5)(Succ(a 4)))
 (And(model(a 6)(a 7)(Succ(a 6)))(And(model(a 8)(a 9)(Succ(a 8)))
 (TypingProgram.model(a 10)(a 9)(Succ(a 8))(a 11)))))).
Definition prices (a:env):=And(Le(a 2)(a 4))(And(Le(ArithmeticScopeCarrier.scope_limit(a 2))(a 4))
 (And(Le(ArithmeticShiftEnvelopes.limit(a 4))(a 6))(And(Le(Workspace.price(regs(a 0)))(a 6))
 (And(Le(a 6)(a 8))(And(Le(ArithmeticRawSubstitutionModelSyntax.target(a 6))(a 8))
 (Le(Workspace.price(a 6))(a 10))))))).
Definition setup (a:env):=And(models a)(prices a).
Lemma setup_sub a f:subst_formula f(setup a)=setup(mapped(st f)a).
Proof. unfold setup,models,prices,TypingProgram.model,model,Workspace.price;cbn [subst_formula];
 rewrite !ArithmeticLeastModelSubstitution.least_subst,!ArithmeticHornModelSubstitution.relative_operator_subst,
 !ArithmeticHornModelSubstitution.original_operator_subst,!ArithmeticTermTowerBounds.iterate_subst,
 ArithmeticScopeCarrier.scope_limit_subst,ArithmeticShiftEnvelopes.limit_subst,ArithmeticRawSubstitutionModelSyntax.target_subst;reflexivity. Qed.
Lemma setup_ren a f:rename_formula f(setup a)=setup(mapped(rn f)a).
Proof. change (rename_formula f(setup(mapped(st a)Var))=setup(mapped(rn f)a));
 rewrite <-setup_sub,ArithmeticFormulaActions.rename_subst_formula,setup_sub;reflexivity. Qed.
Ltac pick n h:=first[exact h|lazymatch n with S ?i=>first[exact(and_left _ _ _ h)|
 let r:=constr:(and_right _ _ _ h) in pick i r] end].
Ltac frame d:=let m:=constr:(and_left _ _ _ d) in let p:=constr:(and_right _ _ _ d) in first[pick 5 m|pick 6 p].
Section Resources.
Variables (G:list formula)(a:env)(F:derives G(setup a)).
Local Definition M:=and_left _ _ _ F.
Local Definition P:=and_right _ _ _ F.
Definition source_six:=and_left _ _ _ (M).
Definition source_raw:=and_left _ _ _ (and_right _ _ _ (M)).
Definition scope_raw:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (M))).
Definition shift_raw:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (M)))).
Definition target_raw:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (M))))).
Definition target_six:=(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (M)))))).
Definition scope_larger:=and_left _ _ _ (P).
Definition scope_room:=and_left _ _ _ (and_right _ _ _ (P)).
Definition shift_room:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (P))).
Definition shift_ctor_room:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (P)))).
Definition target_larger:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (P))))).
Definition sub_room:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (P)))))).
Definition six_room:=(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (P))))))).
End Resources.
Definition copy G B R W T op xs (le:derives G(Le B W))(M:derives G(model B R(Succ B)))
 (N:derives G(model W T(Succ W)))(h:derives G(raw B R op xs)):derives G(raw W T op xs):=
 ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ le M N h.
Lemma mid_shift G a (F:derives G(setup a)):derives G(Le(a 4)(a 6)).
Proof. eapply transitive;[apply ArithmeticShiftEnvelopes.carrier_bound|frame F]. Qed.
Lemma old_final G a (F:derives G(setup a)):derives G(Le(a 2)(a 8)).
Proof. eapply transitive with(t:=a 4);[frame F|eapply transitive;[exact(mid_shift _ _ F)|frame F]]. Qed.
Lemma field G B R op xs j (d:derives G(raw B R op xs)):derives G(Le(nth j xs Zero)B).
Proof. apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ j d). Qed.
Lemma size G B R k t v (M:derives G(model B R(Succ B)))(g:derives G(graph B R k t v)):
 derives G(Le v(bound t)).
Proof. exact(ArithmeticShiftPolynomial.bound _ _ _ _ _ _ M g). Qed.
Print Assumptions size.
