{-# OPTIONS --cubical --safe --guardedness #-}
module NominalRankedEquality where

-- Decidable equality of the existing native ranked type carrier. Witnesses
-- remain those of the original normalized family, including original Typ.
open import PTSPrelude
open import Cubical.Data.Nat.Properties using (discreteℕ)
open import Cubical.Relation.Nullary using (Discrete; yes; no)
import NominalOperations as N
import NormalizedNaturalModel as M
import NormalizedFamilies as F
import NativeCertificates as Certificates

ranked-discrete : {Γ : N.Con} → Discrete (N.RankedTy Γ)
ranked-discrete {Γ} X Y with discreteℕ (fst X) (fst Y)
  | Certificates.term-discrete (F.term (N.rawTy (snd X))) (F.term (N.rawTy (snd Y)))
... | yes a | yes b = yes (cong (N.wrapRanked {Γ})
  (M.ranked-path {Γ = N.rawCon Γ} {A = N.rawRanked X} {B = N.rawRanked Y} (cong₂ _,_ a b)))
... | no bad | _ = no (λ p → bad (cong fst p))
... | _ | no bad = no (λ p → bad (cong (λ Z → F.term (N.rawTy (snd Z))) p))
