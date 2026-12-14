{-# OPTIONS --cubical --safe --guardedness #-}
module NativeTelescopeFold where

-- Close and fill an arbitrary typed body over the existing ranked telescope.
-- This is the finite constructor/method spine used by Church interfaces;
-- it does not identify quotient equations with native beta conversion.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
import NativeTyping as N
import NativeSubstitution as Sub
import NativeAlgebra as Algebra
import BoundedReduction as R
import NativeCatalogueTelescope as T
open import CatalogueStages using (Ranks; []; _∷_)
private variable n m k r : Nat

scope : Nat → Nat → Nat
scope zero n = n
scope (suc k) n = scope k (suc n)

last-type : {rs : Ranks k} → T.Telescope n rs r → N.Term (scope k n)
last-type (T.end A) = A
last-type (T.bind A ts) = last-type ts
last-context : {rs : Ranks k} → N.Context n → T.Telescope n rs r → N.Context (scope k n)
last-context Γ (T.end A) = Γ
last-context Γ (T.bind A ts) = last-context (N.extend Γ A) ts

close : {rs : Ranks k} (ts : T.Telescope n rs r) → N.Term (scope k n) → N.Term n
close (T.end A) body = body
close (T.bind A ts) body = R.lam A (close ts body)

close-typed : {Γ : N.Context n} {rs : Ranks k} (ts : T.Telescope n rs r)
  → T.Typed Γ ts → {body : N.Term (scope k n)}
  → N.Typ (last-context Γ ts) body (last-type ts) → N.Typ Γ (close ts body) (T.term ts)
close-typed (T.end A) h hb = hb
close-typed (T.bind A ts) (hA , hs) hb = N.abstraction hA (close-typed ts hs hb)

filled : {rs : Ranks k} (ts : T.Telescope m rs r)
  → (Fin m → N.Term n) → (Fin k → N.Term n) → Fin (scope k m) → N.Term n
filled (T.end A) σ xs = σ
filled (T.bind A ts) σ xs = filled ts (T.plug σ (xs fzero)) (λ i → xs (fsuc i))

Filling : {rs : Ranks k} (Δ : N.Context n) (ts : T.Telescope m rs r)
  → (Fin m → N.Term n) → (Fin k → N.Term n) → Set
Filling Δ (T.end A) σ xs = Unit
Filling Δ (T.bind A ts) σ xs = N.Typ Δ (xs fzero) (R.replace σ A)
  × Filling Δ ts (T.plug σ (xs fzero)) (λ i → xs (fsuc i))

private
  plug-substitution : (σ : Fin m → N.Term n) (x : N.Term n) (body : N.Term (suc m))
    → R.substitute (R.replace (R.liftSubstitution σ) body) x ≡ R.replace (T.plug σ x) body
  plug-substitution σ x body = Algebra.replace-compose (R.liftSubstitution σ) (R.single x) body
    ∙ Algebra.replace-cong _ (T.plug σ x)
      (λ i → Algebra.fin-cases
        (λ i → R.substitute (R.liftSubstitution σ i) x ≡ T.plug σ x i) i
        refl (λ j → Algebra.substitute-shift (σ j) x)) body

  run-steps : (d : Nat) (xs : Fin d → N.Term n) {f g : N.Term n}
    → R.Steps f g → R.Steps (T.run-tuple d f xs) (T.run-tuple d g xs)
  run-steps zero xs p = p
  run-steps (suc d) xs p = run-steps d (λ i → xs (fsuc i)) (R.steps-app p R.done)

run-typed : {rs : Ranks k} {Δ : N.Context n} (ts : T.Telescope m rs r)
  (σ : Fin m → N.Term n) (xs : Fin k → N.Term n) {f : N.Term n}
  → N.Typ Δ f (R.replace σ (T.term ts)) → Filling Δ ts σ xs
  → N.Typ Δ (T.run-tuple k f xs) (R.replace (filled ts σ xs) (last-type ts))
run-typed (T.end A) σ xs hf hxs = hf
run-typed {Δ = Δ} (T.bind A ts) σ xs hf (hx , hxs) =
  run-typed ts (T.plug σ (xs fzero)) (λ i → xs (fsuc i))
    (subst (N.Typ Δ _) (plug-substitution σ (xs fzero) (T.term ts)) (N.application hf hx)) hxs

fold-typed : {Γ : N.Context m} {Δ : N.Context n} {rs : Ranks k}
  (ts : T.Telescope m rs r) (ht : T.Typed Γ ts) (body : N.Term (scope k m))
  → N.Typ (last-context Γ ts) body (last-type ts)
  → (σ : Fin m → N.Term n) → Sub.TypedSub Γ Δ σ
  → (xs : Fin k → N.Term n) → Filling Δ ts σ xs
  → N.Typ Δ (T.run-tuple k (R.replace σ (close ts body)) xs)
      (R.replace (filled ts σ xs) (last-type ts))
fold-typed ts ht body hb σ hσ xs hxs = run-typed ts σ xs (Sub.typed-replace hσ (close-typed ts ht hb)) hxs

fold-beta : {rs : Ranks k} (ts : T.Telescope m rs r) (body : N.Term (scope k m))
  (σ : Fin m → N.Term n) (xs : Fin k → N.Term n)
  → R.Steps (T.run-tuple k (R.replace σ (close ts body)) xs) (R.replace (filled ts σ xs) body)
fold-beta (T.end A) body σ xs = R.done
fold-beta {k = suc k} (T.bind A ts) body σ xs = R.steps-trans
  (run-steps k (λ i → xs (fsuc i))
    (subst (R.Steps _) (plug-substitution σ (xs fzero) (close ts body)) (R.next R.beta R.done)))
  (fold-beta ts body (T.plug σ (xs fzero)) (λ i → xs (fsuc i)))

lift-all : (k : Nat) → (Fin m → N.Term n) → Fin (scope k m) → N.Term (scope k n)
lift-all zero σ = σ
lift-all (suc k) σ = lift-all k (R.liftSubstitution σ)

close-replace : {rs : Ranks k} (ts : T.Telescope m rs r) (body : N.Term (scope k m))
  (σ : Fin m → N.Term n)
  → close (T.replace-telescope σ ts) (R.replace (lift-all k σ) body) ≡ R.replace σ (close ts body)
close-replace (T.end A) body σ = refl
close-replace (T.bind A ts) body σ = cong (R.lam (R.replace σ A))
  (close-replace ts body (R.liftSubstitution σ))

filled-replace : ∀ {l} {rs : Ranks k} (ts : T.Telescope m rs r)
  (σ : Fin m → N.Term n) (xs : Fin k → N.Term n) (τ : Fin n → N.Term l)
  → (i : Fin (scope k m))
  → filled ts (λ j → R.replace τ (σ j)) (λ j → R.replace τ (xs j)) i
    ≡ R.replace τ (filled ts σ xs i)
filled-replace (T.end A) σ xs τ i = refl
filled-replace (T.bind A ts) σ xs τ i =
  cong (λ ρ → filled ts ρ (λ j → R.replace τ (xs (fsuc j))) i)
    (funExt (λ j → Algebra.fin-cases
      (λ j → T.plug (λ z → R.replace τ (σ z)) (R.replace τ (xs fzero)) j
        ≡ R.replace τ (T.plug σ (xs fzero) j)) j refl (λ _ → refl)))
  ∙ filled-replace ts (T.plug σ (xs fzero)) (λ j → xs (fsuc j)) τ i

result-replace : ∀ {l} {rs : Ranks k} (ts : T.Telescope m rs r)
  (body : N.Term (scope k m)) (σ : Fin m → N.Term n) (xs : Fin k → N.Term n) (τ : Fin n → N.Term l)
  → R.replace τ (R.replace (filled ts σ xs) body)
    ≡ R.replace (filled ts (λ j → R.replace τ (σ j)) (λ j → R.replace τ (xs j))) body
result-replace ts body σ xs τ = Algebra.replace-compose (filled ts σ xs) τ body
  ∙ Algebra.replace-cong _ _ (λ i → sym (filled-replace ts σ xs τ i)) body
