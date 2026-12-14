{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryUniformFamily where

-- Lift an already derived fixed-stage decoder to ANY actual prefix spine.
-- No equality with a canonical application-certificate choice is required.
open import PTSPrelude
open import StrongCombinatory hiding (done; step)
import CatalogueStages as St
open import CombinatoryTupleAppend using (appendTel; extend-sub; appendTuple)
open import CombinatoryCatalogueNaturality using (mapTuple; retargetTuple)
open import CombinatoryTransport using (retargetAp; runAp-cong)
open import CombinatoryLogical using (El-cong)
open Catalogue using (Telescope; end; TupleSpine; runTuple)

AppendedDecoder : ∀ {n a b} {rs : St.Ranks n} (T : Telescope empty rs)
  → (A : Ty (end T) a) → Ty (ext (end T) A) b → Tm empty → Set
AppendedDecoder {a = a} {b = b} T A B closed = {Θ : Con} (σ : Sub Θ (end T)) (x : Tm Θ)
    (px : tyOf x ≡ (a , subTy A σ))
    (ds : TupleSpine (appendTel T A) (extend-sub T A σ x px) (subTm closed (eps {Γ = Θ})))
    (p : tyOf (runTuple (appendTel T A) (extend-sub T A σ x px) (subTm closed (eps {Γ = Θ})) ds)
      ≡ (zero , U b))
    → El b (runTuple (appendTel T A) (extend-sub T A σ x px) (subTm closed (eps {Γ = Θ})) ds) p
      ≡ subTy B (pair σ x px)

module FamilyAfter {n a b : Nat} {rs : St.Ranks n}
  (T : Telescope empty rs) (A : Ty (end T) a) (B : Ty (ext (end T) A) b) (closed : Tm empty)
  (decode-appended : AppendedDecoder T A B closed)
  {Γ : Con} (σ : Sub Γ (end T)) (ds : TupleSpine T σ (subTm closed (eps {Γ = Γ}))) where

  E : Tm Γ
  E = runTuple T σ (subTm closed (eps {Γ = Γ})) ds

  module Reindexed {Θ : Con} (τ : Sub Θ Γ) (x : Tm Θ)
    (px : tyOf x ≡ (a , subTy A (comp σ τ)))
    (d : Ap (subTm E τ) x) (pd : apTy d ≡ (zero , U b)) where
    private
      old-head : Tm Γ
      old-head = subTm closed (eps {Γ = Γ})
      new-head : Tm Θ
      new-head = subTm closed (eps {Γ = Θ})
      head-path : subTm old-head τ ≡ new-head
      head-path = tm-comp closed (eps {Γ = Γ}) τ
        ∙ cong (subTm closed) (eta-empty (comp (eps {Γ = Γ}) τ))
      mapped = mapTuple {Γ = Γ} {Θ = Θ} T σ old-head ds τ
      aligned = retargetTuple {Γ = Θ} T (comp σ τ) (fst mapped) head-path
      ds′ = fst aligned
      prefix : Tm Θ
      prefix = runTuple T (comp σ τ) new-head ds′
      prefix-path : subTm E τ ≡ prefix
      prefix-path = snd mapped ∙ snd aligned
      d′ : Ap prefix x
      d′ = retargetAp d prefix-path refl
      application-path : runAp d ≡ runAp d′
      application-path = runAp-cong d d′ prefix-path refl refl
      appended = appendTuple {Γ = Θ} T A (comp σ τ) new-head x px ds′ d′
      all : Tm Θ
      all = runTuple (appendTel T A) (extend-sub T A (comp σ τ) x px) new-head (fst appended)
      all-path : all ≡ runAp d
      all-path = snd appended ∙ sym application-path
      all-type : tyOf all ≡ (zero , U b)
      all-type = cong tyOf all-path ∙ pd

    decoded : ElApp d b pd ≡ subTy B (pair (comp σ τ) x px)
    decoded = El-cong b (sym all-path) pd all-type
      ∙ decode-appended {Θ} (comp σ τ) x px (fst appended) all-type

  decode-family : {Θ : Con} (τ : Sub Θ Γ) (x : Tm Θ)
    (px : tyOf x ≡ (a , subTy A (comp σ τ)))
    (d : Ap (subTm E τ) x) (pd : apTy d ≡ (zero , U b))
    → ElApp d b pd ≡ subTy B (pair (comp σ τ) x px)
  decode-family τ x px d pd = Reindexed.decoded τ x px d pd
