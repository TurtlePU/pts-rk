{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLeibnizMethods where

-- Dependent equation methods for native Church handler telescopes. Equations
-- are actual Leibniz inhabitants in each result fibre, not function eta or
-- an Agda path asserting equality of the handler's two operations.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import NativeLeibniz
import NativeTyping as N
import NativeSubstitution as Sub
import NativeAlgebra as Algebra
import BoundedReduction as R
private variable n m a b : Nat

fresh-result : (B : N.Term (suc n))
  → R.substitute (R.rename (R.liftRenaming fsuc) B) (R.var fzero) ≡ B
fresh-result B = Algebra.replace-rename (R.liftRenaming fsuc) (R.single (R.var fzero)) B
  ∙ Algebra.replace-cong _ R.var
    (λ i → Algebra.fin-cases
      (λ i → R.single (R.var fzero) (R.liftRenaming fsuc i) ≡ R.var i)
      i refl (λ _ → refl)) B
  ∙ Algebra.replace-id B

fresh-application : {Γ : N.Context n} {A f : N.Term n} {B : N.Term (suc n)}
  → N.Typ Γ f (R.pi A B)
  → N.Typ (N.extend Γ A) (R.app (R.shift f) (R.var fzero)) B
fresh-application {Γ = Γ} {A} {f} {B} hf =
  subst (N.Typ (N.extend Γ A) (R.app (R.shift f) (R.var fzero))) (fresh-result B)
    (N.application (Sub.weakening hf) (N.lookup-var fzero))

pointwise : Nat → N.Term n → N.Term (suc n) → N.Term n → N.Term n → N.Term n
pointwise k A B f g = R.pi A
  (equality k B (R.app (R.shift f) (R.var fzero)) (R.app (R.shift g) (R.var fzero)))

pointwise-sorted : {Γ : N.Context n} {A f g : N.Term n} {B : N.Term (suc n)} (k : Nat)
  → N.Typ Γ A (R.U a) → N.Typ (N.extend Γ A) B (R.U b)
  → N.Typ Γ f (R.pi A B) → N.Typ Γ g (R.pi A B)
  → N.Typ Γ (pointwise k A B f g) (R.U (max (suc a) (equality-rank b k)))
pointwise-sorted k hA hB hf hg = N.product hA
  (equality-sorted k hB (fresh-application hf) (fresh-application hg))

pointwise-instance : (k : Nat) (B : N.Term (suc n)) (f g x : N.Term n)
  → R.substitute (equality k B (R.app (R.shift f) (R.var fzero))
      (R.app (R.shift g) (R.var fzero))) x
    ≡ equality k (R.substitute B x) (R.app f x) (R.app g x)
pointwise-instance k B f g x = equality-replace (R.single x) k B
  (R.app (R.shift f) (R.var fzero)) (R.app (R.shift g) (R.var fzero))
  ∙ cong₂ (equality k (R.substitute B x))
      (cong (λ u → R.app u x) (Algebra.substitute-shift f x))
      (cong (λ u → R.app u x) (Algebra.substitute-shift g x))

pointwise-at : {Γ : N.Context n} {A f g e x : N.Term n} {B : N.Term (suc n)} (k : Nat)
  → N.Typ Γ e (pointwise k A B f g) → N.Typ Γ x A
  → N.Typ Γ (R.app e x) (equality k (R.substitute B x) (R.app f x) (R.app g x))
pointwise-at {Γ = Γ} {f = f} {g} {e} {x} {B} k he hx =
  subst (N.Typ Γ (R.app e x)) (pointwise-instance k B f g x) (N.application he hx)

pointwise-replace : (σ : Fin m → N.Term n) (k : Nat) (A f g : N.Term m) (B : N.Term (suc m))
  → R.replace σ (pointwise k A B f g)
    ≡ pointwise k (R.replace σ A) (R.replace (R.liftSubstitution σ) B) (R.replace σ f) (R.replace σ g)
pointwise-replace σ k A f g B = cong (R.pi (R.replace σ A))
  (equality-replace (R.liftSubstitution σ) k B
    (R.app (R.shift f) (R.var fzero)) (R.app (R.shift g) (R.var fzero))
    ∙ cong₂ (equality k (R.replace (R.liftSubstitution σ) B))
      (cong (λ u → R.app u (R.var fzero)) (Algebra.replace-shift σ f))
      (cong (λ u → R.app u (R.var fzero)) (Algebra.replace-shift σ g)))

pointwise-reflexivity : Nat → N.Term n → N.Term (suc n) → N.Term n → N.Term n
pointwise-reflexivity k A B f = R.lam A
  (reflexivity k B (R.app (R.shift f) (R.var fzero)))

pointwise-reflexivity-typed : {Γ : N.Context n} {A f : N.Term n} {B : N.Term (suc n)} (k : Nat)
  → N.Typ Γ A (R.U a) → N.Typ (N.extend Γ A) B (R.U b) → N.Typ Γ f (R.pi A B)
  → N.Typ Γ (pointwise-reflexivity k A B f) (pointwise k A B f f)
pointwise-reflexivity-typed k hA hB hf = N.abstraction hA
  (reflexivity-typed k hB (fresh-application hf))

reflexivity-replace : (σ : Fin m → N.Term n) (k : Nat) (A x : N.Term m)
  → R.replace σ (reflexivity k A x) ≡ reflexivity k (R.replace σ A) (R.replace σ x)
reflexivity-replace σ k A x = cong (R.lam (motive k (R.replace σ A)))
  (cong (λ y → R.lam (R.app (R.var fzero) y) (R.var fzero)) (Algebra.replace-shift σ x))

pointwise-reflexivity-beta : (k : Nat) (A f x : N.Term n) (B : N.Term (suc n))
  → R.Steps (R.app (pointwise-reflexivity k A B f) x)
      (reflexivity k (R.substitute B x) (R.app f x))
pointwise-reflexivity-beta k A f x B = subst (R.Steps _)
  (reflexivity-replace (R.single x) k B (R.app (R.shift f) (R.var fzero))
    ∙ cong (reflexivity k (R.substitute B x))
      (cong (λ u → R.app u x) (Algebra.substitute-shift f x))) (R.next R.beta R.done)


import NativeLeibnizCongruence as Congruence

-- Changing already typed equation endpoints by ORIGINAL beta conversion.
equality-beta : {A B x x′ y y′ : N.Term n} (k : Nat)
  → N.Beta A B → N.Beta x x′ → N.Beta y y′
  → N.Beta (equality k A x y) (equality k B x′ y′)
equality-beta k pA px py = Algebra.beta-pi
  (Congruence.arrow-beta pA N.beta-refl)
  (Congruence.arrow-beta
    (Algebra.beta-app N.beta-refl (Algebra.beta-rename fsuc px))
    (Algebra.beta-app N.beta-refl (Algebra.beta-rename fsuc py)))

at-endpoints : {Γ : N.Context n} {A B x x′ y y′ e : N.Term n} (k : Nat)
  → N.Typ Γ B (R.U a) → N.Typ Γ x′ B → N.Typ Γ y′ B
  → N.Typ Γ e (equality k A x y)
  → N.Beta A B → N.Beta x x′ → N.Beta y y′
  → N.Typ Γ e (equality k B x′ y′)
at-endpoints k hB hx hy he pA px py = N.conversion he
  (equality-sorted k hB hx hy) (equality-beta k pA px py)

-- Every originally typed beta equality has this explicit Leibniz witness.
-- This direction supplies equations for native expansions, not a rule
-- reflecting arbitrary encoded equality proofs into native conversion.
beta-witness : {Γ : N.Context n} {A x y : N.Term n} (k : Nat)
  → N.Typ Γ A (R.U a) → N.Typ Γ x A → N.Typ Γ y A → N.Beta x y
  → N.Typ Γ (reflexivity k A x) (equality k A x y)
beta-witness k hA hx hy p = at-endpoints k hA hx hy
  (reflexivity-typed k hA hx) N.beta-refl N.beta-refl p
