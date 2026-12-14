{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryTupleSplit where

-- Extract the prior tuple and final argument of an appended telescope.
-- These are actual projections of the supplied substitution.
open import PTSPrelude
import StrongCombinatory as C
import CatalogueStages as St
import CombinatoryArgumentRealization as V
open import CombinatoryTupleAppend using (appendTel; extend-sub)
open C.Catalogue using (Telescope; done; step; end; base-sub)
private variable Γ Δ : C.Con

before : ∀ {n a} {rs : St.Ranks n} (T : Telescope Δ rs)
  (A : C.Ty (end T) a) → C.Sub Γ (end (appendTel T A)) → C.Sub Γ (end T)
before done A σ = C.fstS σ
before (step D T) A σ = before T A σ

last : ∀ {n a} {rs : St.Ranks n} (T : Telescope Δ rs)
  (A : C.Ty (end T) a) → C.Sub Γ (end (appendTel T A)) → C.Tm Γ
last done A σ = C.sndS σ
last (step D T) A σ = last T A σ

last-typed : ∀ {n a} {rs : St.Ranks n} (T : Telescope Δ rs)
  (A : C.Ty (end T) a) (σ : C.Sub Γ (end (appendTel T A)))
  → C.tyOf (last T A σ) ≡ (a , C.subTy A (before T A σ))
last-typed done A σ = C.sndType σ
last-typed (step D T) A σ = last-typed T A σ

base-before : ∀ {n a} {rs : St.Ranks n} (T : Telescope Δ rs)
  (A : C.Ty (end T) a) (σ : C.Sub Γ (end (appendTel T A)))
  → base-sub T (before T A σ) ≡ base-sub (appendTel T A) σ
base-before done A σ = refl
base-before (step D T) A σ = cong C.fstS (base-before T A σ)

values-split : ∀ {n a} {rs : St.Ranks n} (T : Telescope Δ rs)
  (A : C.Ty (end T) a) (σ : C.Sub Γ (end (appendTel T A)))
  → V.values (appendTel T A) σ ≡ V.snoc (V.values T (before T A σ)) (last T A σ)
values-split done A σ = refl
values-split (step D T) A σ = cong₂ V.prepend
  (cong C.sndS (sym (base-before T A σ))) (values-split T A σ)

reassemble : ∀ {n a} {rs : St.Ranks n} (T : Telescope Δ rs)
  (A : C.Ty (end T) a) (σ : C.Sub Γ (end (appendTel T A)))
  → extend-sub T A (before T A σ) (last T A σ) (last-typed T A σ) ≡ σ
reassemble done A σ = C.eta-pair σ
reassemble (step D T) A σ = reassemble T A σ
