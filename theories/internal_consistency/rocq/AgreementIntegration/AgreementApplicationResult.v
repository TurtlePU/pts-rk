(** The induction witness is a written, padded certificate in one fixed table.
    Existential elimination preserves all ambient assumptions. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticTypedVariable ArithmeticContextInsertionSyntax
 ArithmeticFusedSymbolicVectorClock ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticCallEnvelope ArithmeticShiftEnvelopes
 ArithmeticFiniteChoiceSyntax ArithmeticPositiveMonotonicity ArithmeticInductionSyntax ArithmeticFiniteSetActions ArithmeticLeastModelSubstitution
 ArithmeticHornModelSubstitution ArithmeticRelativeModelCarrier ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From AgreementIntegration Require Import AgreementApplicationBudget AgreementSelectorStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Definition row V H n e s t:=fact H(Succ V) Tree [n;e;s;t].
Lemma row_sub V H n e s t f:subst_formula f(row V H n e s t)=
 row(subst_term f V)(subst_term f H)(subst_term f n)(subst_term f e)(subst_term f s)(subst_term f t).
Proof. unfold row;rewrite fact_subst;reflexivity. Qed.
Lemma row_ren V H n e s t f:rename_formula f(row V H n e s t)=row(rn f V)(rn f H)(rn f n)(rn f e)(rn f s)(rn f t).
Proof. unfold row;rewrite fact_rename;reflexivity. Qed.
Lemma fund_ren b e w f:rename_formula f(funded b e w)=funded(rn f b)(rn f e)(rn f w).
Proof. unfold funded,exponent_at;rewrite ArithmeticCallEnvelope.envelope_rename,ArithmeticShiftEnvelopes.exponent_rename;
 cbn [rename_term];rewrite ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Lemma app_ren op t u f:rn f(applied op t u)=applied op(rn f t)(rn f u).
Proof. destruct op;apply ArithmeticBinaryConstructors.binary_rename. Qed.
Lemma app_sub op t u f:subst_term f(applied op t u)=applied op(subst_term f t)(subst_term f u).
Proof. destruct op;apply ArithmeticContextInsertionSyntax.binary_subst. Qed.
Definition result base V H n e s t:=BEx (capacity base e)
 (And(funded(sh base)(sh e)(Var 0))(row(sh V)(sh H)(sh n)(Var 0)(sh s)(sh t))).
Lemma cap_ren b e f:rn f(capacity b e)=capacity(rn f b)(rn f e).
Proof. unfold capacity,exponent_at;cbn [rename_term].
 rewrite ArithmeticShiftEnvelopes.exponent_rename;cbn [rename_term];rewrite ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Lemma result_ren b V H n e s t f:rename_formula f(result b V H n e s t)=
 result(rn f b)(rn f V)(rn f H)(rn f n)(rn f e)(rn f s)(rn f t).
Proof. unfold result,BEx;cbn [rename_formula];rewrite fund_ren,row_ren,!ArithmeticFormulaActions.rename_shift,cap_ren;reflexivity. Qed.
Lemma result_sub b V H n e s t f:subst_formula f(result b V H n e s t)=
 result(subst_term f b)(subst_term f V)(subst_term f H)(subst_term f n)(subst_term f e)(subst_term f s)(subst_term f t).
Proof. unfold result,BEx;cbn [subst_formula];rewrite funded_sub,row_sub,!ArithmeticDigitSubstitution.lift_shift,capacity_sub;reflexivity. Qed.
Definition put G b V H n e s t w (cost:derives G(funded b e w))(stored:derives G(row V H n w s t)):
 derives G(result b V H n e s t).
Proof. apply(ex_intro _ _ w);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite funded_sub,row_sub;
 cbn [subst_term replace_zero];rewrite !ArithmeticEquality.instantiate_shift_term.
 apply and_intro;[exact(bound _ _ _ _ cost)|apply and_intro;assumption]. Qed.
Definition take G b V H n e s t Z (P:derives G(result b V H n e s t))
 (go:forall J f w,TypingViews.moves G J f->derives J(funded(rn f b)(rn f e)w)->
  derives J(row(rn f V)(rn f H)(rn f n)w(rn f s)(rn f t))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact P|]. apply(go _ S(Var 0));[intros A D;apply under,renaming,D|
 eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here]. Qed.
Definition scope R W n side:=fact R(Succ W) Scope[n;side].
Definition seed p:=Add(p 0)(p 7).
Definition base p:=Workspace.price(seed p).
Definition cap p:=capacity(base p)(p 0).
Definition bank p:=And(TypingProgram.model(p 4)(p 2)(Succ(p 6))(p 5))
 (And(model(p 6)(p 2)(Succ(p 6)))(And(Eq(p 3)(Succ(p 6)))
 (And(ArithmeticPositiveMonotonicity.included(p 1)(p 5)(Succ(p 0)))
 (And(Le (p 0)(p 4))(And(Le(base p)(p 6))(Le(receiver(cap p))(p 4))))))).
Lemma incl_sub X Y n f:subst_formula f(ArithmeticPositiveMonotonicity.included X Y n)=
 ArithmeticPositiveMonotonicity.included(subst_term f X)(subst_term f Y)(subst_term f n).
Proof. unfold ArithmeticPositiveMonotonicity.included;rewrite ArithmeticFiniteChoiceSyntax.before_subst;
 cbn [subst_formula];rewrite !ArithmeticFiniteSetActions.member_subst,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma bank_at p:subst_formula p(bank Var)=bank p.
Proof. unfold bank,base,cap,seed,TypingProgram.model,model;cbn [subst_formula];
 rewrite !ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst,
 ArithmeticHornModelSubstitution.original_operator_subst,incl_sub,receiver_sub,capacity_sub,!priced_sub;reflexivity. Qed.
Definition query op p n e s t:=result (base p)(p 4)(p 5)n e(applied op s(p 7))(applied op t(p 7)).
Definition point op p n e s t:=Imp(row(p 0)(p 1)n e s t)(Imp(scope(p 2)(p 6)n(p 7))(query op p n e s t)).
Definition invariant op:=point op (fun i=>Var(4+i))(Var 1)(Var 0)(Var 2)(Var 3).
Lemma at_point op p x:ArithmeticFusedSymbolicVectorClock.value 4(invariant op)p x=point op p(x 1)(x 0)(x 2)(x 3).
Proof. unfold ArithmeticFusedSymbolicVectorClock.value,invariant,point,scope,query,base,seed;cbn [subst_formula];
 rewrite row_sub,fact_subst,result_sub,priced_sub,!app_sub;reflexivity. Qed.
Lemma point_bounded op:bounded(invariant op).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|]].
 apply bounded_ex,bounded_and;[constructor|apply fact_bounded]. Qed.
