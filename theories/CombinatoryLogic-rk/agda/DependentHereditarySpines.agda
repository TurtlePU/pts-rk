{-# OPTIONS --cubical --safe --guardedness #-}
module DependentHereditarySpines where

-- A substituted neutral spine inherits its head's type-rank bound, including
-- after normalization of that spine. This is the missing comparison used
-- before decreasing the rank at the next hereditary application.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-trans)
import BoundedReduction as Raw
import NativeTyping as Native
import NativeInversion as Inversion
import NativeRanks as Ranks
open import DependentBracketImages
open import DependentStrongImages

private
  variable m n : Nat

head-variable : {t : Code n} → Neutral t → Fin n
head-variable (free i) = i
head-variable (application f x) = head-variable f

-- This relation is proof-side native syntax only; it records successive
-- applications of the displayed head without any lambda construction.
data Spine (h : Native.Term n) : Native.Term n → Set where
  head : Spine h h
  argument : {f : Native.Term n} → Spine h f → (x : Native.Term n)
    → Spine h (Raw.app f x)

instantiated-spine : {t : Code m} (p : Neutral t) (σ : Fin m → Native.Term n)
  → Spine (σ (head-variable p)) (Raw.replace σ (read-neutral p))
instantiated-spine (free i) σ = head
instantiated-spine (application f x) σ =
  argument (instantiated-spine f σ) (Raw.replace σ (readback x))

spine-rank-bound : {Γ : Native.Context n} {h t : Native.Term n} {r s : Nat}
  → Native.WellFormed Γ → Spine h t
  → Ranks.TypeRank Γ t r → Ranks.TypeRank Γ h s → r ≤ s
spine-rank-bound wf head ht hh = subst (_≤ _) (sym (Ranks.type-rank-unique wf ht hh)) ≤-refl
spine-rank-bound wf (argument p x) ht@(_ , h , _) hh with Inversion.app-inversion h
... | A , B , hf , hx , e with Ranks.typing-type-rank wf hf
... | q , hq = ≤-trans (Ranks.application-rank-le-function wf ht hq)
  (spine-rank-bound wf p hq hh)

spine-rank-bound-after-reduction : {Γ : Native.Context n}
  {h t u T : Native.Term n} {r s : Nat}
  → Native.WellFormed Γ → Spine h t → Native.Typ Γ t T
  → Raw.Steps t u → Ranks.TypeRank Γ u r → Ranks.TypeRank Γ h s → r ≤ s
spine-rank-bound-after-reduction wf p ht steps hu hh with Ranks.typing-type-rank wf ht
... | q , hq = subst (_≤ _) (Ranks.type-rank-unique wf (Ranks.type-rank-reduction wf hq steps) hu)
  (spine-rank-bound wf p hq hh)

-- In hereditary substitution, choose σ = single(normal argument). When
-- the neutral head is the replaced variable, the right-hand rank is exactly
-- the substitution's rank parameter, not the codomain rank or a guessed fuel.
instantiated-neutral-bound : {Γ : Native.Context n} {t : Code m}
  (p : Neutral t) (σ : Fin m → Native.Term n) {u T : Native.Term n} {r s : Nat}
  → Native.WellFormed Γ → Native.Typ Γ (Raw.replace σ (read-neutral p)) T
  → Raw.Steps (Raw.replace σ (read-neutral p)) u
  → Ranks.TypeRank Γ u r → Ranks.TypeRank Γ (σ (head-variable p)) s → r ≤ s
instantiated-neutral-bound p σ wf ht steps hu hh =
  spine-rank-bound-after-reduction wf (instantiated-spine p σ) ht steps hu hh
