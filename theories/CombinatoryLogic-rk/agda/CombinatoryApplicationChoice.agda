{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryApplicationChoice where

-- Application at the same subjects and result classifier is independent
-- of its annotation certificate, by the existing app-sub law at identity.
open import PTSPrelude
import StrongCombinatory as C
import CombinatoryRealizationTransport as Existing

ranked-id : ∀ {Γ} (A : C.RankedTy Γ) → C.subRanked A C.id ≡ A
ranked-id (r , A) i = r , C.ty-id A i

same-result : ∀ {Γ} {f x : C.Tm Γ} (d e : C.Ap f x)
  → C.apTy d ≡ C.apTy e → C.runAp d ≡ C.runAp e
same-result = Existing.application-unique-at-result
