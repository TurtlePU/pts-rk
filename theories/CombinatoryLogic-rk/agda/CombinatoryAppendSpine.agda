{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryAppendSpine where

-- Append an application to the projections of the actual supplied tuple,
-- returning to that very tuple by its proved eta law.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (J)
import StrongCombinatory as C
import CatalogueStages as St
import CombinatoryAppendPackage as P
open import CombinatoryTupleAppend using (appendTel; appendTuple)
open import CombinatoryTupleSplit
open C.Catalogue using (Telescope; done; step; end; TupleSpine; runTuple)
private variable Γ Δ : C.Con

change-sub : ∀ {n} {rs : St.Ranks n} (T : Telescope Δ rs)
  {σ τ : C.Sub Γ (end T)} (p : σ ≡ τ) (f : C.Tm Γ) (ds : TupleSpine T σ f)
  → Σ (TupleSpine T τ f) (λ es → runTuple T σ f ds ≡ runTuple T τ f es)
change-sub T {σ = σ} p f ds = J
  (λ τ p → Σ (TupleSpine T τ f) (λ es → runTuple T σ f ds ≡ runTuple T τ f es))
  (ds , refl) p

append : ∀ {n a} {rs : St.Ranks n} (T : Telescope Δ rs)
  (A : C.Ty (end T) a) (σ : C.Sub Γ (end (appendTel T A))) (f : C.Tm Γ)
  (ds : TupleSpine T (before T A σ) f)
  (d : C.Ap (runTuple T (before T A σ) f ds) (last T A σ))
  → Σ (TupleSpine (appendTel T A) σ f)
      (λ more → runTuple (appendTel T A) σ f more ≡ C.runAp d)
append T A σ f ds d = fst aligned , sym (snd aligned) ∙ snd more
  where
  more = appendTuple T A (before T A σ) f (last T A σ) (last-typed T A σ) ds d
  aligned = change-sub (appendTel T A) (reassemble T A σ) f (fst more)

tail-sub : ∀ {n a b} {rs : St.Ranks n} (T : Telescope Δ rs)
  (A : C.Ty (end T) a) (B : C.Ty (C.ext (end T) A) b)
  (σ : C.Sub Γ (end (appendTel T A)))
  → C.subTy (P.tail T A B) σ
    ≡ C.subTy B (C.pair (before T A σ) (last T A σ) (last-typed T A σ))
tail-sub done A B σ = cong (C.subTy B) (sym (C.eta-pair σ))
tail-sub (step D T) A B σ = tail-sub T A B σ
