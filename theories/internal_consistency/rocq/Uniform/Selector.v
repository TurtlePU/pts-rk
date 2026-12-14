(** A canonical-height specialization of the two branches of Visser 5.1.
    Arithmetic uses the project's primitive order. The explicit local order
    checks below are part of the virtual class. *)
From Stdlib Require Import List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language Certificates.
Import ListNotations FirstOrder FunctionalSyntax.

Definition arv u v :=
 Both (Not(Eq(Next u)(N 0))) (Both (Arr(Eq(Next u)(Next v))(Eq u v))
 (Both (Eq(Plus u(N 0))u) (Both (Eq(Plus u(Next v))(Next(Plus u v)))
 (Both (Eq(Times u(N 0))(N 0)) (Eq(Times u(Next v))(Plus(Times u v)u)))))).
Definition arithmetic x :=
 within 12 x (Both (Either(Eq(V 12)(N 0))(witness 14 x (Eq(Next(V 14))(V 12))))
    (within 13 x (arv(V 12)(V 13)))).
Definition order x :=
 Both (Le x x) (Both (within 12 x (within 13 (V 12) (Le(V 13)x)))
 (Both (All 12 (Either(Le(V 12)x)(Le(Next x)(V 12))))
 (Both (All 12 (Either(Le(V 12)x)(Le x(V 12))))
       (within 12 x (Arr(Le x(V 12))(Eq(V 12)x)))))).
Definition local := Both (order(V 0)) (Both (arithmetic(V 0)) (Ex 1 level_template)).
Definition good_template := Both local (within 0 (V 11) local).
Definition valuation {n} (g:term n) := set (set (@empty n) 0 g) 11 g.
Definition level {n} (m z:term n) := fm(set(valuation m)1 z)level_template.
Definition good {n} (g:term n) := fm(valuation g)good_template.
Definition boundary {n} (g:term n) := conjunction (good g)(neg(good(successor g))).
Definition finite_branch : formula 0 := existential(boundary(variable fzero)).
Definition closed_branch : formula 0 :=
 universal(implication(good(variable fzero))(good(successor(variable fzero)))).
