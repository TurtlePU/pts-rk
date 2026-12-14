{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryTupleViews where

-- Convert a fixed source telescope to the SNOC view used by argument
-- realization. Endpoint contexts are exact indices of the view.
open import PTSPrelude
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CatalogueStages as St
import CombinatoryArgumentRealization as V
open import CombinatoryTupleInputs using (Telescope; empty; snoc; values; module Inputs)

private variable Γ Δ Θ Ξ : C.Con

append : V.Values Γ → V.Values Γ → V.Values Γ
append xs V.empty = xs
append xs (V.snoc ys y) = V.snoc (append xs ys) y

singleton-append : (x : C.Tm Γ) (ys : V.Values Γ)
  → append (V.snoc V.empty x) ys ≡ V.prepend x ys
singleton-append x V.empty = refl
singleton-append x (V.snoc ys y) = cong (λ zs → V.snoc zs y) (singleton-append x ys)

concat : Telescope Γ Δ → Telescope Δ Θ → Telescope Γ Θ
concat L empty = L
concat L (snoc M D) = snoc (concat L M) D

start-sub : (L : Telescope Γ Δ) → C.Sub Θ Δ → C.Sub Θ Γ
start-sub empty σ = σ
start-sub (snoc L D) σ = start-sub L (C.fstS σ)

concat-start : (L : Telescope Γ Δ) (M : Telescope Δ Θ) (σ : C.Sub Ξ Θ)
  → start-sub (concat L M) σ ≡ start-sub L (start-sub M σ)
concat-start L empty σ = refl
concat-start L (snoc M D) σ = concat-start L M (C.fstS σ)

concat-values : (L : Telescope Γ Δ) (M : Telescope Δ Θ) (σ : C.Sub Ξ Θ)
  → values (concat L M) σ ≡ append (values L (start-sub M σ)) (values M σ)
concat-values L empty σ = refl
concat-values L (snoc M D) σ = cong (λ vs → V.snoc vs (C.sndS σ))
  (concat-values L M (C.fstS σ))

view : ∀ {n} {rs : St.Ranks n} (T : C.Catalogue.Telescope Γ rs)
  → Telescope Γ (C.Catalogue.end T)
view C.Catalogue.done = empty
view (C.Catalogue.step D T) = concat (snoc empty D) (view T)

view-start : ∀ {n} {rs : St.Ranks n} (T : C.Catalogue.Telescope Γ rs)
  (σ : C.Sub Δ (C.Catalogue.end T)) → start-sub (view T) σ ≡ C.Catalogue.base-sub T σ
view-start C.Catalogue.done σ = refl
view-start (C.Catalogue.step D T) σ = concat-start (snoc empty D) (view T) σ
  ∙ cong C.fstS (view-start T σ)

view-values : ∀ {n} {rs : St.Ranks n} (T : C.Catalogue.Telescope Γ rs)
  (σ : C.Sub Δ (C.Catalogue.end T)) → values (view T) σ ≡ V.values T σ
view-values C.Catalogue.done σ = refl
view-values (C.Catalogue.step D T) σ = concat-values (snoc empty D) (view T) σ
  ∙ singleton-append (C.sndS (start-sub (view T) σ)) (values (view T) σ)
  ∙ cong₂ V.prepend (cong C.sndS (view-start T σ)) (view-values T σ)

inputs-realize : ∀ {n k} (Ω : A.CatalogueSource.Context n) {rs : St.Ranks k}
  (T : C.Catalogue.Telescope C.empty rs) (xs : Inputs.Arguments Ω (view T))
  → V.Tuple Ω T (Inputs.collect Ω xs) (Inputs.codes Ω xs)
inputs-realize Ω T xs = subst (V.Realizes Ω (Inputs.codes Ω xs))
  (view-values T (Inputs.collect Ω xs)) (Inputs.realized Ω xs)
