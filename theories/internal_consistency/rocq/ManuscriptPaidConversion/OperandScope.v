(** Reconstruct the scope of the erased replacement from its Code in an
    arbitrarily wide donor. The scope service for the signed walk depends
    only on its ambient depth and its actual erased syntax. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticScopePolynomialRecovery ArithmeticScopeCarrier
 ArithmeticOriginalModelExistence ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticSourceModelWitnesses ArithmeticCallSyntax.
From ManuscriptArithmeticEquations Require AgreementScope.
From ManuscriptErasureScope Require Scope.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassSignedWalk Require RoundFunds.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation rn:=rename_term.
Definition price a:=ArithmeticScopePolynomialRecovery.capacity(ArithmeticScopeCarrier.scope_limit a).
Definition scratch k V W:=Add W(Add(Workspace.price V)(AgreementScope.scope_width k)).
Lemma scratch_ren k V W f:rn f(scratch k V W)=scratch k(rn f V)(rn f W).
Proof. unfold scratch,Workspace.price;cbn[rename_term];rewrite ArithmeticTermTowerBounds.iterate_rename;unfold AgreementScope.scope_width;rewrite ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Lemma price_ren a f:rn f(price a)=price(rn f a).
Proof. unfold price;rewrite ArithmeticScopePolynomialRecovery.capacity_rename,ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Lemma fits G v n w (nd:derives G(Le n(it 16 v)))(sz:derives G(Le w(it 16 v))):
 derives G(Le(price(Add n w))(RoundFunds.basis v)).
Proof.
 pose (sum:=ArithmeticTermTowerBounds.sum_bound G n w _ nd sz).
 pose proof(ArithmeticTermTowerBounds.expression_bound(price(Var 0))G(fun _=>Add n w)(it 18 v)(fun _=>sum))as b.
 unfold price in b;rewrite ArithmeticScopePolynomialRecovery.capacity_subst,ArithmeticScopeCarrier.scope_limit_subst in b.
 change(derives G(Le(price(Add n w))(it(135+18)v)));rewrite ArithmeticTermTowerBounds.iterate_add.
 eapply transitive;[exact b|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Lemma digits_ren k f:rn f(AgreementScope.scope_width k)=AgreementScope.scope_width k.
Proof. unfold AgreementScope.scope_width;apply ArithmeticCallSyntax.numeral_rename. Qed.
Local Opaque AgreementScope.scope_width.
Theorem recover_at G V H W R n a w B P U
 (raw:derives G(model W R(Succ W)))(old:derives G(TypingProgram.model V R(Succ W)H))
 (code:derives G(erases V H n a w))(dest:derives G(model B P(Succ B)))(room:derives G(Le(price(Add n w))B))
 (inc:derives G(Le W U))(fee:derives G(Le(Workspace.price V)U))(digits:derives G(Le(AgreementScope.scope_width 5)U)):
 derives G(fact P(Succ B)Scope[n;w]).
Proof.
 eapply ex_elim;[exact(ArithmeticOriginalModelExistence.exists_model G U(Succ U))|].
 match goal with |-derives (?F::?I) _=>pose(mv:=ArithmeticSourceModelWitnesses.under_binder G F);pose(aux:=and_right _ _ _(here I F)) end.
 pose proof(mv _ raw)as src;pose proof(mv _ dest)as dst;rewrite model_rename in src,dst.
 pose proof(mv _ old)as origin;rewrite model_ren in origin. pose proof(mv _ code)as c;rewrite erases_ren in c.
 pose proof(mv _ room)as width;cbn[rename_formula]in width;rewrite price_ren in width.
 pose proof(mv _ fee)as fee';cbn[rename_formula]in fee';unfold Workspace.price in fee';rewrite ArithmeticTermTowerBounds.iterate_rename in fee'.
 pose proof(mv _ digits)as di;cbn[rename_formula]in di;rewrite digits_ren in di.
 pose(sc:=Scope.scope _ (rn S V)(rn S H)(rn S W)(rn S R)(rn S U)(Var 0)
    origin src aux(mv _ inc)fee' di(rn S n)(rn S a)(rn S w)c).
 unfold shift_formula;rewrite fact_rename;cbn[map rename_term].
 exact(ArithmeticScopePolynomialRecovery.from_fields _ (rn S U)(Var 0)(rn S B)(rn S P)(Add(rn S n)(rn S w))
   (rn S n)(rn S w)aux dst width sc(ArithmeticAdditionCancellation.extend_right _ _ _)(ArithmeticDigitBounds.extend_left _ _ _)).
Qed.
Theorem recover G V H W R n a w B P
 (raw:derives G(model W R(Succ W)))(old:derives G(TypingProgram.model V R(Succ W)H))
 (code:derives G(erases V H n a w))(dest:derives G(model B P(Succ B)))(room:derives G(Le(price(Add n w))B)):
 derives G(fact P(Succ B)Scope[n;w]).
Proof.
 pose(s:=Workspace.price V). pose(d:=AgreementScope.scope_width 5).
 pose(more:=ArithmeticDigitBounds.extend_left G W(Add s d)).
 exact(recover_at G V H W R n a w B P(scratch 5 V W)raw old code dest room
    (ArithmeticAdditionCancellation.extend_right _ _ _)
    (transitive _ _ _ _(ArithmeticAdditionCancellation.extend_right G s d)more)
    (transitive _ _ _ _(ArithmeticDigitBounds.extend_left G s d)more)).
Qed.
Print Assumptions fits.
Print Assumptions recover.
