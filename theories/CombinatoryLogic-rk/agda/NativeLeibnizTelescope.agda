{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLeibnizTelescope where

open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import NativeLeibniz
open import NativeLeibnizMethods using (fresh-application)
import NativeTyping as N
import NativeAlgebra as Algebra
import BoundedReduction as R
private variable n m : Nat

-- The same construction closes a dependent law over an arbitrary finite
-- method/constructor telescope. Every binder and result rank is explicit.
import NativeCatalogueTelescope as Telescope
import NativeTelescopeFold as Fold
open import CatalogueStages using (Ranks; []; _∷_)
private variable d r : Nat

method-law : {rs : Ranks d} (ts : Telescope.Telescope n rs r)
  → N.Term n → N.Term n → (k : Nat) → Telescope.Telescope n rs (equality-rank r k)
method-law (Telescope.end A) f g k = Telescope.end (equality k A f g)
method-law (Telescope.bind A ts) f g k = Telescope.bind A
  (method-law ts (R.app (R.shift f) (R.var fzero)) (R.app (R.shift g) (R.var fzero)) k)

method-law-typed : {Γ : N.Context n} {rs : Ranks d} (ts : Telescope.Telescope n rs r)
  {f g : N.Term n} (k : Nat) → Telescope.Typed Γ ts
  → N.Typ Γ f (Telescope.term ts) → N.Typ Γ g (Telescope.term ts)
  → Telescope.Typed Γ (method-law ts f g k)
method-law-typed (Telescope.end A) k hA hf hg = equality-sorted k hA hf hg
method-law-typed (Telescope.bind A ts) k (hA , hs) hf hg = hA ,
  method-law-typed ts k hs (fresh-application hf) (fresh-application hg)

method-law-sorted : {Γ : N.Context n} {rs : Ranks d} (ts : Telescope.Telescope n rs r)
  {f g : N.Term n} (k : Nat) → Telescope.Typed Γ ts
  → N.Typ Γ f (Telescope.term ts) → N.Typ Γ g (Telescope.term ts)
  → N.Typ Γ (Telescope.term (method-law ts f g k))
      (R.U (Telescope.product-rank rs (equality-rank r k)))
method-law-sorted ts {f} {g} k hs hf hg =
  Telescope.term-typed (method-law ts f g k) (method-law-typed ts k hs hf hg)

method-reflexivity : {rs : Ranks d} (ts : Telescope.Telescope n rs r)
  → N.Term n → Nat → N.Term n
method-reflexivity (Telescope.end A) f k = reflexivity k A f
method-reflexivity (Telescope.bind A ts) f k = R.lam A
  (method-reflexivity ts (R.app (R.shift f) (R.var fzero)) k)

method-reflexivity-typed : {Γ : N.Context n} {rs : Ranks d} (ts : Telescope.Telescope n rs r)
  {f : N.Term n} (k : Nat) → Telescope.Typed Γ ts → N.Typ Γ f (Telescope.term ts)
  → N.Typ Γ (method-reflexivity ts f k) (Telescope.term (method-law ts f f k))
method-reflexivity-typed (Telescope.end A) k hA hf = reflexivity-typed k hA hf
method-reflexivity-typed (Telescope.bind A ts) k (hA , hs) hf = N.abstraction hA
  (method-reflexivity-typed ts k hs (fresh-application hf))

method-endpoint : {rs : Ranks d} (ts : Telescope.Telescope n rs r)
  → N.Term n → N.Term (Fold.scope d n)
method-endpoint (Telescope.end A) f = f
method-endpoint (Telescope.bind A ts) f = method-endpoint ts (R.app (R.shift f) (R.var fzero))

method-last-type : {rs : Ranks d} (ts : Telescope.Telescope n rs r) (f g : N.Term n) (k : Nat)
  → Fold.last-type (method-law ts f g k)
    ≡ equality k (Fold.last-type ts) (method-endpoint ts f) (method-endpoint ts g)
method-last-type (Telescope.end A) f g k = refl
method-last-type (Telescope.bind A ts) f g k =
  method-last-type ts (R.app (R.shift f) (R.var fzero)) (R.app (R.shift g) (R.var fzero)) k

method-endpoint-instance : {rs : Ranks d} (ts : Telescope.Telescope m rs r)
  (f : N.Term m) (σ : Fin m → N.Term n) (xs : Fin d → N.Term n)
  → R.replace (Fold.filled ts σ xs) (method-endpoint ts f)
    ≡ Telescope.run-tuple d (R.replace σ f) xs
method-endpoint-instance (Telescope.end A) f σ xs = refl
method-endpoint-instance {d = suc d} (Telescope.bind A ts) f σ xs =
  method-endpoint-instance ts (R.app (R.shift f) (R.var fzero))
    (Telescope.plug σ (xs fzero)) (λ i → xs (fsuc i))
  ∙ cong (λ g → Telescope.run-tuple d (R.app g (xs fzero)) (λ i → xs (fsuc i)))
    (Algebra.replace-rename fsuc (Telescope.plug σ (xs fzero)) f)

method-filled : {rs : Ranks d} (ts : Telescope.Telescope m rs r) (f g : N.Term m) (k : Nat)
  (σ : Fin m → N.Term n) (xs : Fin d → N.Term n) (i : Fin (Fold.scope d m))
  → Fold.filled (method-law ts f g k) σ xs i ≡ Fold.filled ts σ xs i
method-filled (Telescope.end A) f g k σ xs i = refl
method-filled (Telescope.bind A ts) f g k σ xs i =
  method-filled ts (R.app (R.shift f) (R.var fzero)) (R.app (R.shift g) (R.var fzero)) k
    (Telescope.plug σ (xs fzero)) (λ j → xs (fsuc j)) i

method-filling : {rs : Ranks d} (Δ : N.Context n) (ts : Telescope.Telescope m rs r)
  (f g : N.Term m) (k : Nat) (σ : Fin m → N.Term n) (xs : Fin d → N.Term n)
  → Fold.Filling Δ ts σ xs → Fold.Filling Δ (method-law ts f g k) σ xs
method-filling Δ (Telescope.end A) f g k σ xs hs = hs
method-filling Δ (Telescope.bind A ts) f g k σ xs (hx , hs) = hx ,
  method-filling Δ ts (R.app (R.shift f) (R.var fzero)) (R.app (R.shift g) (R.var fzero)) k
    (Telescope.plug σ (xs fzero)) (λ j → xs (fsuc j)) hs

method-instance : {rs : Ranks d} (ts : Telescope.Telescope m rs r) (f g : N.Term m) (k : Nat)
  (σ : Fin m → N.Term n) (xs : Fin d → N.Term n)
  → R.replace (Fold.filled (method-law ts f g k) σ xs) (Fold.last-type (method-law ts f g k))
    ≡ equality k (R.replace (Fold.filled ts σ xs) (Fold.last-type ts))
        (Telescope.run-tuple d (R.replace σ f) xs) (Telescope.run-tuple d (R.replace σ g) xs)
method-instance ts f g k σ xs =
  Algebra.replace-cong _ _ (method-filled ts f g k σ xs) (Fold.last-type (method-law ts f g k))
  ∙ cong (R.replace (Fold.filled ts σ xs)) (method-last-type ts f g k)
  ∙ equality-replace (Fold.filled ts σ xs) k (Fold.last-type ts) (method-endpoint ts f) (method-endpoint ts g)
  ∙ cong₂ (equality k (R.replace (Fold.filled ts σ xs) (Fold.last-type ts)))
    (method-endpoint-instance ts f σ xs) (method-endpoint-instance ts g σ xs)

method-law-at : {rs : Ranks d} {Δ : N.Context n} (ts : Telescope.Telescope m rs r)
  (f g : N.Term m) (k : Nat) (σ : Fin m → N.Term n) (xs : Fin d → N.Term n) {e : N.Term n}
  → N.Typ Δ e (R.replace σ (Telescope.term (method-law ts f g k)))
  → Fold.Filling Δ ts σ xs
  → N.Typ Δ (Telescope.run-tuple d e xs)
      (equality k (R.replace (Fold.filled ts σ xs) (Fold.last-type ts))
        (Telescope.run-tuple d (R.replace σ f) xs) (Telescope.run-tuple d (R.replace σ g) xs))
method-law-at {Δ = Δ} ts f g k σ xs {e} he hs =
  subst (N.Typ Δ (Telescope.run-tuple _ e xs)) (method-instance ts f g k σ xs)
    (Fold.run-typed (method-law ts f g k) σ xs he (method-filling Δ ts f g k σ xs hs))

method-reflexivity-closed : {rs : Ranks d} (ts : Telescope.Telescope n rs r) (f : N.Term n) (k : Nat)
  → method-reflexivity ts f k ≡ Fold.close (method-law ts f f k)
      (reflexivity k (Fold.last-type ts) (method-endpoint ts f))
method-reflexivity-closed (Telescope.end A) f k = refl
method-reflexivity-closed (Telescope.bind A ts) f k = cong (R.lam A)
  (method-reflexivity-closed ts (R.app (R.shift f) (R.var fzero)) k)

open import NativeLeibnizMethods using (reflexivity-replace)

method-reflexivity-beta : {rs : Ranks d} (ts : Telescope.Telescope m rs r) (f : N.Term m) (k : Nat)
  (σ : Fin m → N.Term n) (xs : Fin d → N.Term n)
  → R.Steps (Telescope.run-tuple d (R.replace σ (method-reflexivity ts f k)) xs)
      (reflexivity k (R.replace (Fold.filled ts σ xs) (Fold.last-type ts))
        (Telescope.run-tuple d (R.replace σ f) xs))
method-reflexivity-beta {d = d} ts f k σ xs =
  subst (λ e → R.Steps (Telescope.run-tuple d (R.replace σ e) xs)
    (reflexivity k (R.replace (Fold.filled ts σ xs) (Fold.last-type ts))
      (Telescope.run-tuple d (R.replace σ f) xs)))
    (sym (method-reflexivity-closed ts f k))
    (subst (R.Steps _) endpoint
      (Fold.fold-beta (method-law ts f f k)
        (reflexivity k (Fold.last-type ts) (method-endpoint ts f)) σ xs))
  where
  endpoint : R.replace (Fold.filled (method-law ts f f k) σ xs)
      (reflexivity k (Fold.last-type ts) (method-endpoint ts f))
    ≡ reflexivity k (R.replace (Fold.filled ts σ xs) (Fold.last-type ts))
        (Telescope.run-tuple d (R.replace σ f) xs)
  endpoint = Algebra.replace-cong _ _ (method-filled ts f f k σ xs)
      (reflexivity k (Fold.last-type ts) (method-endpoint ts f))
    ∙ reflexivity-replace (Fold.filled ts σ xs) k (Fold.last-type ts) (method-endpoint ts f)
    ∙ cong (reflexivity k (R.replace (Fold.filled ts σ xs) (Fold.last-type ts)))
        (method-endpoint-instance ts f σ xs)
