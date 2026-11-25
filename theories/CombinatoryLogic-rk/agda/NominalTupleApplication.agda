{-# OPTIONS --cubical --safe --guardedness #-}
module NominalTupleApplication where
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Sigma.Base using (_×_)
open import NominalModel using (Model)
open import NominalModelApplication using (Application)
open import NominalStructure using (body)
open import NativeTyping using (Beta; beta-refl; beta-trans; beta-sym)
open import NativeAlgebra using (beta-app)
open import NativeInversion using (beta-path)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT
import NominalStructure
import NominalOperations as N
import NativeCatalogueTelescope as T
import NativeConfluence as Confluence
import CatalogueStages as St
import BoundedReduction as R
import NormalizedNaturalModel as Native

-- A proof-side certificate for a sequence of ordinary target applications.
-- It adds no source syntax or evaluator. Every edge uses the supplied target
-- operation with its actual independent domain/codomain typing guards.
module Chains (m : Model) (operation : Application m) where
  open NominalStructure.Structure m
  open Application operation
  Chain : {Γ : Con} (d : Nat) → Tm Γ → (Fin d → Tm Γ) → Tm Γ → Set
  Chain zero f xs out = f ≡ out
  Chain {Γ} (suc d) f xs out = Σ Nat λ a → Σ Nat λ b → Σ (Ty Γ a) λ A →
    Σ (Ty (ext Γ A) b) λ B →
    Σ (tyOf f ≡ (max (suc a) b , Pi A B)) λ pf →
    Σ (tyOf (xs fzero) ≡ (a , subTy A id)) λ px →
    Chain d (apply A B f (xs fzero) pf px) (λ i → xs (fsuc i)) out

  abstract
    run-beta : ∀ {n} (d : Nat) (xs : Fin d → R.Raw Nat n) {t u : R.Raw Nat n}
      → Beta t u → Beta (T.run-tuple d t xs) (T.run-tuple d u xs)
    run-beta zero xs p = p
    run-beta (suc d) xs p = run-beta d (λ i → xs (fsuc i)) (beta-app p beta-refl)

    chain-sound : {Γ : Con} (d : Nat) (f : Tm Γ) (xs : Fin d → Tm Γ) (out : Tm Γ)
      → Chain d f xs out → ∥ Beta (T.run-tuple d (body f) (λ i → body (xs i))) (body out) ∥₁
    chain-sound zero f xs out p = ∣ beta-path (cong body p) ∣₁
    chain-sound (suc d) f xs out (a , b , A , B , pf , px , rest) =
      PT.rec2 squash₁ (λ edge tail → ∣ beta-trans (run-beta d (λ i → body (xs (fsuc i))) edge) tail ∣₁)
        (apply-sound A B f (xs fzero) pf px)
        (chain-sound d (apply A B f (xs fzero) pf px) (λ i → xs (fsuc i)) out rest)

    exposed-tuple : ∀ {l k r} {rs : St.Ranks k} {Γ : Con}
      (ts : T.Telescope l rs r) (e : Fin (suc k))
      (σ : Fin l → R.Raw Nat (Native.length (N.rawCon Γ)))
      (f : Tm Γ) (xs : Fin (St.index e) → Tm Γ) (out : Tm Γ)
      → ∥ Beta (R.replace σ (T.exposed ts e)) (body f) ∥₁
      → Chain (St.index e) f xs out
      → ∥ Beta (body out) (T.remaining ts e σ (λ i → body (xs i))) ∥₁
    exposed-tuple ts e σ f xs out start chain = PT.rec2 squash₁
      (λ initial applied → ∣ beta-trans (beta-sym applied)
        (beta-trans (run-beta (St.index e) (λ i → body (xs i)) (beta-sym initial))
          (Confluence.steps-beta (T.tuple-beta ts e σ (λ i → body (xs i))))) ∣₁)
      start (chain-sound (St.index e) f xs out chain)
