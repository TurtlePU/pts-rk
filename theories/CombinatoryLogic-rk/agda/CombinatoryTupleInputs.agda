{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryTupleInputs where

-- Construct actual substitutions from independently realized, ordinarily
-- typed arguments. The input representation follows the compiler's SNOC
-- recursion, rather than asking its caller for a completed substitution.
open import PTSPrelude
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryPrefixReannotation as P
import CombinatoryArgumentRealization as V

private variable Γ Δ Θ : C.Con

data Telescope (Γ : C.Con) : C.Con → Set where
  empty : Telescope Γ Γ
  snoc : ∀ {Δ r} → Telescope Γ Δ → (D : C.Ty Δ r) → Telescope Γ (C.ext Δ D)

values : (T : Telescope Γ Δ) → C.Sub Θ Δ → V.Values Θ
values empty σ = V.empty
values (snoc T D) σ = V.snoc (values T (C.fstS σ)) (C.sndS σ)

module Inputs {n : Nat} (Ω : A.CatalogueSource.Context n) where
  private W = A.CatalogueSource.world Ω

  data Arguments : ∀ {Δ} → Telescope C.empty Δ → Set
  collect : ∀ {Δ} {T : Telescope C.empty Δ} → Arguments T → C.Sub W Δ

  data Arguments where
    empty : Arguments empty
    snoc : ∀ {Δ r} {T : Telescope C.empty Δ} {D : C.Ty Δ r}
      (xs : Arguments T) (x : A.CatalogueSource.Code n) (t : C.Tm W)
      → A.CatalogueSource.Realizes Ω x t
      → C.tyOf t ≡ (r , C.subTy D (collect xs)) → Arguments (snoc T D)

  collect empty = C.eps
  collect (snoc xs x t d p) = C.pair (collect xs) t p

  codes : ∀ {Δ} {T : Telescope C.empty Δ} → Arguments T → P.Arguments n
  codes empty = P.empty
  codes (snoc xs x t d p) = P.snoc (codes xs) x

  realized : ∀ {Δ} {T : Telescope C.empty Δ} (xs : Arguments T)
    → V.Realizes Ω (codes xs) (values T (collect xs))
  realized empty = V.empty-values
  realized (snoc {T = T} xs x t d p) = subst (V.Realizes Ω (P.snoc (codes xs) x))
    (sym (cong₂ V.snoc
      (cong (values T) (C.beta-fst (collect xs) t p))
      (C.beta-snd-derived (collect xs) t p)))
    (V.snoc-values (realized xs) d)
