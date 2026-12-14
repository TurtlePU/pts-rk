{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatorySubstitutionRules where

-- Finite relational certificates for lookup and literal substitution.
-- The Church carrier needs no recursively defined native substitution operator.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import ChurchRuleSyntax as R
import ChurchRuleExtension as E
open import ChurchRuleNotation
import CombinatoryDataTree as D
import CombinatoryLiteralPatterns as P
import CombinatoryLiteralEquality as Eq
import CombinatoryReadbackRules as Readback
open import CombinatoryImageRules using
  (Tuple; []; _∷_; lookup; one; two; fields2; fields3; tag; univ; atom; variable-code; app)
private variable m n : Nat

lookup-pattern substitution single-pattern : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
lookup-pattern env i t = tag 3 (fields3 env i t)
substitution env t u = tag 4 (fields3 env t u)
single-pattern x t u = tag 9 (fields3 x t u)
lookup-judgment substituted single-judgment : D.Tree → D.Tree → D.Tree → D.Tree
lookup-judgment env i t = D.tag 3 (D.field3 env i t)
substituted env t u = D.tag 4 (D.field3 env t u)
single-judgment x t u = D.tag 9 (D.field3 x t u)

environment : (Fin m → P.Code n) → D.Tree
environment {m = zero} σ = D.leaf
environment {m = suc m} σ = D.node (D.literal (σ fzero)) (environment (λ i → σ (fsuc i)))

new-schemas : Tuple R.Rule 11
new-schemas =
  R.rule 2 0 (λ ()) (lookup-pattern (R.node v0 v1) R.leaf v0) ∷
  R.rule 4 1 (lookup (lookup-pattern v1 v2 v3 ∷ []))
    (lookup-pattern (R.node v0 v1) (R.node R.leaf v2) v3) ∷
  R.rule 2 0 (λ ()) (substitution v0 (univ v1) (univ v1)) ∷
  R.rule 2 0 (λ ()) (substitution v0 (atom v1) (atom v1)) ∷
  R.rule 3 1 (lookup (lookup-pattern v0 v1 v2 ∷ [])) (substitution v0 (variable-code v1) v2) ∷
  R.rule 5 2 (lookup (substitution v0 v1 v2 ∷ substitution v0 v3 v4 ∷ []))
    (substitution v0 (app v1 v3) (app v2 v4)) ∷
  R.rule 2 0 (λ ()) (single-pattern v0 (univ v1) (univ v1)) ∷
  R.rule 2 0 (λ ()) (single-pattern v0 (atom v1) (atom v1)) ∷
  R.rule 1 0 (λ ()) (single-pattern v0 (variable-code R.leaf) v0) ∷
  R.rule 2 0 (λ ()) (single-pattern v0 (variable-code (R.node R.leaf v1)) (variable-code v1)) ∷
  R.rule 5 2 (lookup (single-pattern v0 v1 v2 ∷ single-pattern v0 v3 v4 ∷ []))
    (single-pattern v0 (app v1 v3) (app v2 v4)) ∷ []

schemas : Tuple R.Rule 23
schemas = E.append Readback.schemas new-schemas
rules : Fin 23 → R.Rule
rules = lookup schemas

lookup-proof : (σ : Fin m → P.Code n) (i : Fin m)
  → R.Derivation rules (lookup-judgment (environment σ) (D.number (St.index i)) (D.literal (σ i)))
lookup-proof {m = zero} σ ()
lookup-proof {m = suc m} σ i = St.fin-cases
  (λ i → R.Derivation rules (lookup-judgment (environment σ) (D.number (St.index i)) (D.literal (σ i)))) i
  (R.apply (E.right 12 fzero) (lookup (D.literal (σ fzero) ∷ environment (λ j → σ (fsuc j)) ∷ [])) (λ ()))
  (λ j → R.apply (E.right 12 (fsuc fzero))
    (lookup (D.literal (σ fzero) ∷ environment (λ k → σ (fsuc k)) ∷ D.number (St.index j) ∷ D.literal (σ (fsuc j)) ∷ []))
    (one (lookup-proof (λ k → σ (fsuc k)) j)))

represented : (σ : Fin m → P.Code n) (t : P.Code m)
  → R.Derivation rules (substituted (environment σ) (D.literal t) (D.literal (Eq.replace σ t)))
represented σ (P.universe r) = R.apply (E.right 12 (fsuc (fsuc fzero)))
  (lookup (environment σ ∷ D.number r ∷ [])) (λ ())
represented σ (P.atom h) = R.apply (E.right 12 (fsuc (fsuc (fsuc fzero))))
  (lookup (environment σ ∷ D.atom h ∷ [])) (λ ())
represented σ (P.var i) = R.apply (E.right 12 (fsuc (fsuc (fsuc (fsuc fzero)))))
  (lookup (environment σ ∷ D.number (St.index i) ∷ D.literal (σ i) ∷ []))
  (one (lookup-proof σ i))
represented σ (f P.· x) = R.apply (E.right 12 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
  (lookup (environment σ ∷ D.literal f ∷ D.literal (Eq.replace σ f) ∷ D.literal x ∷ D.literal (Eq.replace σ x) ∷ []))
  (two (represented σ f) (represented σ x))

single-proof : (x : P.Code n) (t : P.Code (suc n))
  → R.Derivation rules (single-judgment (D.literal x) (D.literal t) (D.literal (Eq.replace (Eq.single x) t)))
single-proof x (P.universe r) = R.apply (E.right 12 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
  (lookup (D.literal x ∷ D.number r ∷ [])) (λ ())
single-proof x (P.atom h) = R.apply (E.right 12 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
  (lookup (D.literal x ∷ D.atom h ∷ [])) (λ ())
single-proof x (P.var i) = St.fin-cases
  (λ i → R.Derivation rules (single-judgment (D.literal x) (D.literal (P.var i)) (D.literal (Eq.single x i)))) i
  (R.apply (E.right 12 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))
    (lookup (D.literal x ∷ [])) (λ ()))
  (λ j → R.apply (E.right 12 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))
    (lookup (D.literal x ∷ D.number (St.index j) ∷ [])) (λ ()))
single-proof x (f P.· y) = R.apply (E.right 12 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))
  (lookup (D.literal x ∷ D.literal f ∷ D.literal (Eq.replace (Eq.single x) f) ∷ D.literal y ∷ D.literal (Eq.replace (Eq.single x) y) ∷ []))
  (two (single-proof x f) (single-proof x y))
