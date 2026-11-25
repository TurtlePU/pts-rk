{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryEqualityRules where

-- The equality rules and their auxiliary finite environment relation.
-- Head reconstruction uses an explicit fixed-head expansion certificate;
-- it does not assert equality of arbitrary observationally equal functions.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import ChurchRuleSyntax as R
import ChurchRuleExtension as E
open import ChurchRuleNotation
import CombinatoryDataTree as D
import CombinatoryReadbackRules as Readback
import CombinatorySubstitutionRules as Substitution
open import CombinatoryImageRules using
  (Tuple; []; _∷_; lookup; fields2; tag; univ; app; atom; identity; constant; distributor; image)
private variable n : Nat

equal environments head : R.Pattern n → R.Pattern n → R.Pattern n
equal t u = tag 2 (fields2 t u)
environments σ τ = tag 5 (fields2 σ τ)
head h t = tag 7 (fields2 h t)
i7 : R.Pattern n → R.Pattern n → R.Pattern n
i7 a b = atom (tag 5 (fields2 a b))

equation environment-equation head-judgment : D.Tree → D.Tree → D.Tree
equation t u = D.tag 2 (D.field2 t u)
environment-equation σ τ = D.tag 5 (D.field2 σ τ)
head-judgment h t = D.tag 7 (D.field2 h t)

new-schemas : Tuple R.Rule 15
new-schemas =
  R.rule 1 0 (λ ()) (equal v0 v0) ∷
  R.rule 2 1 (lookup (equal v0 v1 ∷ [])) (equal v1 v0) ∷
  R.rule 3 2 (lookup (equal v0 v1 ∷ equal v1 v2 ∷ [])) (equal v0 v2) ∷
  R.rule 4 2 (lookup (equal v0 v1 ∷ equal v2 v3 ∷ [])) (equal (app v0 v2) (app v1 v3)) ∷
  R.rule 3 0 (λ ()) (equal (app (app (identity v0) v1) v2) v2) ∷
  R.rule 6 0 (λ ()) (equal (app (app (app (app (constant v0 v1) v2) v3) v4) v5) v4) ∷
  R.rule 9 0 (λ ()) (equal
    (app (app (app (app (app (app (distributor v0 v1 v2) v3) v4) v5) v6) v7) v8)
    (app (app v6 v8) (app v7 v8))) ∷
  R.rule 4 0 (λ ()) (equal (app (app (i7 v0 v1) v2) v3) (univ v1)) ∷
  R.rule 6 4 (lookup (image v0 v2 v4 ∷ image v1 v3 v5 ∷ equal v0 v1 ∷ equal v4 v5 ∷ [])) (equal v2 v3) ∷
  R.rule 10 4 (lookup (image v4 v6 v8 ∷ image v5 v7 v9 ∷ equal v4 v5 ∷ equal v8 v9 ∷ []))
    (equal (app (app (Readback.product-atom v0 v1) v4) v6) (app (app (Readback.product-atom v2 v3) v5) v7)) ∷
  R.rule 5 2 (lookup (image v0 v1 v2 ∷ Substitution.single-pattern v3 v2 v4 ∷ [])) (equal (app v1 v3) v4) ∷
  R.rule 3 2 (lookup (head v0 v1 ∷ Readback.reads v2 v1 ∷ [])) (equal (atom v0) v2) ∷
  R.rule 6 4 (lookup (equal v2 v3 ∷ environments v0 v1 ∷ Substitution.substitution v0 v2 v4 ∷ Substitution.substitution v1 v3 v5 ∷ []))
    (equal v4 v5) ∷
  R.rule 0 0 (λ ()) (environments R.leaf R.leaf) ∷
  R.rule 4 2 (lookup (equal v0 v1 ∷ environments v2 v3 ∷ [])) (environments (R.node v0 v2) (R.node v1 v3)) ∷ []

schemas : Tuple R.Rule 38
schemas = E.append Substitution.schemas new-schemas
rules : Fin 38 → R.Rule
rules = lookup schemas
