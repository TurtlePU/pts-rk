(** Keep the replacement scoped in one small original model as each actual
    younger binder shifts it. The model size depends on the initial width. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticScopePolynomialRecovery ArithmeticShiftOutputScope
 ArithmeticShiftPolynomial ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticSuccessorDeductions
 ArithmeticDigitBounds ArithmeticTermTowerBounds ArithmeticRawSubstitutionModelSyntax.
From ManuscriptOperandWeakening Require CertificatePrice.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation allowance:=CertificatePrice.allowance.
Definition size W:=Add(Add W W)(allowance W W).
Definition width W:=ArithmeticScopePolynomialRecovery.capacity(ArithmeticScopeCarrier.scope_limit(size W)).
Definition account W R k n u:=And(Le n(Add W k))(And(Le u(allowance W k))(fact R(Succ(width W))Scope[n;u])).

Lemma recover G W R B S k n u (old:derives G(model B S(Succ B)))(dst:derives G(model(width W)R(Succ(width W))))
 (depth:derives G(Le n(Add W k)))(price:derives G(Le u(allowance W k)))(steps:derives G(Le k W))
 (sc:derives G(fact S(Succ B)Scope[n;u])):derives G(account W R k n u).
Proof.
 apply and_intro;[exact depth|apply and_intro;[exact price|]].
 eapply ArithmeticScopePolynomialRecovery.from_fields with (A:=size W);[exact old|exact dst|apply reflexive|exact sc| |].
 - eapply transitive;[exact depth|]. eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact steps|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[exact price|]. eapply transitive;[apply CertificatePrice.ceiling;[apply reflexive|exact steps]|apply ArithmeticDigitBounds.extend_left].
Qed.

Theorem root G W O R n u (old:derives G(model W O(Succ W)))(dst:derives G(model(width W)R(Succ(width W))))
 (scope:derives G(fact O(Succ W)Scope[n;u])):derives G(account W R Zero n u).
Proof.
 eapply(recover G W R W O Zero n u old dst);[| |apply zero|exact scope].
 - eapply transitive;[exact(Workspace.field _ _ _ _ _ 0 scope)|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[exact(Workspace.field _ _ _ _ _ 1 scope)|apply CertificatePrice.initial].
Qed.

Theorem binder G W R Q S k n u y (dst:derives G(model(width W)R(Succ(width W))))
 (raw:derives G(model Q S(Succ Q)))(space:derives G(Le(ArithmeticShiftEnvelopes.limit(width W))Q))
 (steps:derives G(Le(Succ k)W))(prior:derives G(account W R k n u))
 (moved:derives G(fact S(Succ Q)Shift[Zero;u;y])):derives G(account W R(Succ k)(Succ n)y).
Proof.
 eapply(recover G W R Q S (Succ k)(Succ n)y raw dst);[| |exact steps|].
 - eapply right_equality;[apply symmetry,arithmetic,addition_successor|].
   apply ArithmeticSuccessorDeductions.successor_monotone;exact(and_left _ _ _ prior).
 - exact(CertificatePrice.crossing _ _ _ _ _ (and_left _ _ _(and_right _ _ _ prior))
    (ArithmeticShiftPolynomial.bound _ _ _ _ _ _ raw moved)).
 - exact(ArithmeticShiftOutputScope.output_scope _ _ _ _ _ _ _ _ _ dst raw space(zero _ _)(and_right _ _ _(and_right _ _ _ prior))moved).
Qed.
Print Assumptions root.
Print Assumptions binder.

Lemma width_sub W f:subst_term f(width W)=width(subst_term f W).
Proof. unfold width;rewrite ArithmeticScopePolynomialRecovery.capacity_subst,ArithmeticScopeCarrier.scope_limit_subst;reflexivity. Qed.
Lemma width_ren W f:rename_term f(width W)=width(rename_term f W).
Proof. unfold width;rewrite ArithmeticScopePolynomialRecovery.capacity_rename,ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Lemma account_sub W R i n u f:subst_formula f(account W R i n u)=account(subst_term f W)(subst_term f R)(subst_term f i)(subst_term f n)(subst_term f u).
Proof. unfold account;cbn [subst_formula];rewrite fact_subst;cbn[map subst_term];rewrite width_sub;reflexivity. Qed.
Lemma account_ren W R i n u f:rename_formula f(account W R i n u)=account(rename_term f W)(rename_term f R)(rename_term f i)(rename_term f n)(rename_term f u).
Proof. unfold account;cbn [rename_formula];rewrite fact_rename;cbn[map rename_term];rewrite width_ren;reflexivity. Qed.
Lemma equal G W R i n u m y (d:derives G(Eq n m))(t:derives G(Eq u y))(row:derives G(account W R i n u)):
 derives G(account W R i m y).
Proof. apply and_intro;[eapply left_equality;[exact d|exact(and_left _ _ _ row)]|apply and_intro].
 - eapply left_equality;[exact t|exact(and_left _ _ _(and_right _ _ _ row))].
 - exact(two_equal _ _ _ _ _ _ _ _ d t(and_right _ _ _(and_right _ _ _ row))).
Qed.
