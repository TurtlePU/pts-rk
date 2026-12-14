{-# OPTIONS --cubical --safe --guardedness #-}
module SKStrongEquality where

-- A source-defined beta-only strong equality on the existing intrinsically
-- simply typed, binder-free Code grammar. This is a feasibility component,
-- not dependent PTS adequacy. The new equations are proved native-beta sound.
open import PTSPrelude
open import BinderFreeCore using (Ty; ι; _⇒_)
import BinderFreeCore as SK
import BinderFreeBoundary as B
import SKSource as L
open L using (Con; ε; _▻_)
open import SKBracket using (Code; s; k; label; cv; _·_; bracket; Env; eval;
  compile-open; expand-source-at; compile-open-correct; erase-expand-at;
  abstract-correct; extendEnv; k-applied; s-applied)
import BoundedReduction as R
open import NativeTyping using (Beta; beta-refl; beta-sym; beta-trans)
open import NativeAlgebra using (beta-app; beta-lam)
open import NativeConfluence using (steps-beta)
open import NativeInversion using (beta-path)

private
  variable
    Γ : Con
    A D E : Ty
    n m : Nat

-- Only these two fixed atom reconstructions are added. General function eta
-- is deliberately absent: eta is not native beta sound for neutral values.
infix 10 _≈_
data _≈_ {Γ : Con} : {A : Ty} → Code Γ A → Code Γ A → Set where
  eq-refl : {t : Code Γ A} → t ≈ t
  eq-sym : {t u : Code Γ A} → t ≈ u → u ≈ t
  eq-trans : {t u v : Code Γ A} → t ≈ u → u ≈ v → t ≈ v
  eq-app : {f g : Code Γ (A ⇒ D)} {x y : Code Γ A}
    → f ≈ g → x ≈ y → f · x ≈ g · y
  beta-K : (x : Code Γ A) (y : Code Γ D) → k · x · y ≈ x
  beta-S : (f : Code Γ (A ⇒ D ⇒ E)) (g : Code Γ (A ⇒ D)) (x : Code Γ A)
    → s · f · g · x ≈ (f · x) · (g · x)
  xi : {t u : Code (Γ ▻ A) D} → t ≈ u → bracket t ≈ bracket u
  atom-K : k {A = A} {D = D} ≈ compile-open (expand-source-at (SK.K {A} {D}))
  atom-S : s {A = A} {D = D} {E = E}
    ≈ compile-open (expand-source-at (SK.S {A} {D} {E}))

private
  expand-replace : (σ : R.Fin m → R.Raw Nat n) (t : SK.Tm A)
    → R.replace σ (B.expand t) ≡ B.expand t
  expand-replace σ (SK.S {A} {D} {E}) = cong₂ R.lam
    (B.decode-replace σ (A ⇒ D ⇒ E))
    (cong₂ R.lam (B.decode-replace (R.liftSubstitution σ) (A ⇒ D))
      (cong (λ T → R.lam T (R.app
        (R.app (R.var (R.fsuc (R.fsuc R.fzero))) (R.var R.fzero))
        (R.app (R.var (R.fsuc R.fzero)) (R.var R.fzero))))
        (B.decode-replace (R.liftSubstitution (R.liftSubstitution σ)) A)))
  expand-replace σ (SK.K {A} {D}) = cong₂ R.lam (B.decode-replace σ A)
    (cong (λ T → R.lam T (R.var (R.fsuc R.fzero)))
      (B.decode-replace (R.liftSubstitution σ) D))
  expand-replace σ (SK.ground j) = refl
  expand-replace σ (f SK.· x) = cong₂ R.app
    (expand-replace σ f) (expand-replace σ x)

  atom-reconstruction : (t : SK.Tm A) (ρ : Env Γ n)
    → Beta (B.expand t) (eval (compile-open (expand-source-at t)) ρ)
  atom-reconstruction t ρ = beta-sym (beta-trans
    (steps-beta (compile-open-correct (expand-source-at t) ρ))
    (beta-path (cong (R.replace ρ) (erase-expand-at t) ∙ expand-replace ρ t)))

-- Soundness holds for arbitrary environments, which is what the xi case
-- needs. No semantic equality occurs in the source equality constructors.
sound : {t u : Code Γ A} → t ≈ u → (ρ : Env Γ n)
  → Beta (eval t ρ) (eval u ρ)
sound eq-refl ρ = beta-refl
sound (eq-sym p) ρ = beta-sym (sound p ρ)
sound (eq-trans p q) ρ = beta-trans (sound p ρ) (sound q ρ)
sound (eq-app p q) ρ = beta-app (sound p ρ) (sound q ρ)
sound (beta-K x y) ρ = steps-beta (k-applied (eval x ρ) (eval y ρ))
sound (beta-S f g x) ρ = steps-beta (s-applied (eval f ρ) (eval g ρ) (eval x ρ))
sound (xi {t = t} {u = u} p) ρ = beta-trans
  (steps-beta (abstract-correct t ρ))
  (beta-trans (beta-lam beta-refl (sound p (extendEnv ρ)))
    (beta-sym (steps-beta (abstract-correct u ρ))))
sound atom-K ρ = atom-reconstruction SK.K ρ
sound atom-S ρ = atom-reconstruction SK.S ρ

-- The fixed K reconstruction gives a native-beta equation between distinct
-- unsaturated spines. Its use does not license eta for arbitrary functions.
k-reconstruction : {Γ : Con} {A D : Ty}
  → k {Γ = Γ} {A = A} {D = D}
    ≈ s · (k · k) · SKBracket.identity
k-reconstruction = atom-K

-- A source expansion used only in correspondence proofs. Values and source
-- equality still have the binder-free Code grammar above.
unfold : Code Γ A → L.Source Γ A
unfold s = expand-source-at SK.S
unfold k = expand-source-at SK.K
unfold (label j) = L.ground j
unfold (cv x) = L.var x
unfold (f · x) = L.app (unfold f) (unfold x)

-- The missing combinatory round trip is now a source theorem. It follows
-- by structural recursion on codes, with no normalization/reflection premise.
compile-unfold : (c : Code Γ A) → compile-open (unfold c) ≈ c
compile-unfold s = eq-sym atom-S
compile-unfold k = eq-sym atom-K
compile-unfold (label j) = eq-refl
compile-unfold (cv x) = eq-refl
compile-unfold (f · x) = eq-app (compile-unfold f) (compile-unfold x)

embed : SK.Tm A → Code Γ A
embed SK.S = s
embed SK.K = k
embed (SK.ground j) = label j
embed (f SK.· x) = embed f · embed x

eval-embed : (t : SK.Tm A) (ρ : Env Γ n) → eval (embed t) ρ ≡ B.expand t
eval-embed SK.S ρ = refl
eval-embed SK.K ρ = refl
eval-embed (SK.ground j) ρ = refl
eval-embed (f SK.· x) ρ = cong₂ R.app (eval-embed f ρ) (eval-embed x ρ)

open import Cubical.Data.Empty using (⊥)

-- The repair is still beta-only: the existing typed eta counterexample
-- remains distinguishable even after adding xi and atom reconstruction.
eta-remains-distinct : embed {Γ = ε} B.eta-code ≈ embed B.arrow-identity-code → ⊥
eta-remains-distinct p = B.eta-not-beta-identity
  (beta-trans (beta-path (sym (eval-embed B.eta-code R.var)))
    (beta-trans (sound p R.var) (beta-path (eval-embed B.arrow-identity-code R.var))))
