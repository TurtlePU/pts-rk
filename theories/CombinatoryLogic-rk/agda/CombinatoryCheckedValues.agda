{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCheckedValues where

-- Principal inferred values contain only rank, source codes and irrelevant
-- checker-success fields. Original typing is recovered by the existing safe
-- checkers; comparing whole values never evaluates their certificates.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (J)
open import CombinatoryCheckedNormal using (Con; Ty; Tm; native; scope; from-type; from-term-at)
import CombinatoryInferredResult as Infer
import CombinatoryNormalAlgebra as N
import CombinatoryNormalValues as V
import CombinatoryNormalInferredEvidence as E
private variable n : Nat

record Value (Γ : Con n) : Set where
  constructor value
  field
    rank : Nat
    type : Ty Γ rank
    term : Tm type

inferred : {Γ : Con n} → Value Γ → Infer.Inferred n
inferred v = Infer.inferred (Tm.code (Value.term v)) (Ty.code (Value.type v)) (Value.rank v)

make : (Γ : Con n) (d : Infer.Inferred n) → E.Evidence (native Γ) (scope Γ) d → Value Γ
make Γ d e = value (Infer.Inferred.rank d)
  (from-type {Γ = Γ} (N.normal-type (Infer.Inferred.type d) (E.Evidence.classifier e)))
  (from-term-at (from-type {Γ = Γ} (N.normal-type (Infer.Inferred.type d) (E.Evidence.classifier e))) refl
    (N.normal-term (Infer.Inferred.term d) (E.Evidence.subject e)))

make-data : (Γ : Con n) (d : Infer.Inferred n) (e : E.Evidence (native Γ) (scope Γ) d)
  → inferred (make Γ d e) ≡ d
make-data Γ d e = refl

-- An open definitional equality of the WHOLE dependent value, including its
-- type index, for arbitrary original typing/canonical/proper proof histories.
history : (Γ : Con n) (d : Infer.Inferred n) (e e′ : E.Evidence (native Γ) (scope Γ) d)
  → make Γ d e ≡ make Γ d e′
history Γ d e e′ = refl

congruence : (Γ : Con n) {d d′ : Infer.Inferred n} (p : d ≡ d′)
  (e : E.Evidence (native Γ) (scope Γ) d) (e′ : E.Evidence (native Γ) (scope Γ) d′)
  → make Γ d e ≡ make Γ d′ e′
congruence Γ {d} p e e′ = J
  (λ d′ _ → (e′ : E.Evidence (native Γ) (scope Γ) d′) → make Γ d e ≡ make Γ d′ e′)
  (history Γ d e) p e′

from-value : (Γ : Con n) → V.Value (native Γ) (scope Γ) → Value Γ
from-value Γ v = make Γ (E.inferred v) (E.from-value v)

from-value-data : (Γ : Con n) (v : V.Value (native Γ) (scope Γ))
  → inferred (from-value Γ v) ≡ E.inferred v
from-value-data Γ v = refl
