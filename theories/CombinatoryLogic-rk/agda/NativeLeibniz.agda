{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLeibniz where

-- Ranked object equality in the ORIGINAL annotated PTS. The predicate rank
-- is explicit; an equality proof is an ordinary term, never beta reflection.
-- This is the Agda counterpart of self_interpreter/IndexedEquality.v.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import NativeTyping as Native
import NativeSubstitution as Sub
import NativeAlgebra as Algebra
import BoundedReduction as Raw
private variable n a b : Nat

arrow : Native.Term n → Native.Term n → Native.Term n
arrow A B = Raw.pi A (Raw.shift B)

arrow-sorted : {Γ : Native.Context n} {A B : Native.Term n}
  → Native.Typ Γ A (Raw.U a) → Native.Typ Γ B (Raw.U b)
  → Native.Typ Γ (arrow A B) (Raw.U (max (suc a) b))
arrow-sorted hA hB = Native.product hA (Sub.weakening hB)

arrow-apply : {Γ : Native.Context n} {A B f x : Native.Term n}
  → Native.Typ Γ f (arrow A B) → Native.Typ Γ x A → Native.Typ Γ (Raw.app f x) B
arrow-apply {Γ = Γ} {B = B} {x = x} hf hx = subst (Native.Typ Γ _) (Algebra.substitute-shift B x) (Native.application hf hx)

motive : Nat → Native.Term n → Native.Term n
motive k A = arrow A (Raw.U k)

predicate-rank : Nat → Nat
predicate-rank r = max (suc r) zero

equality-rank : Nat → Nat → Nat
equality-rank r k = max (suc (predicate-rank r)) (max (suc k) k)

at-fresh : Native.Term n → Native.Term (suc n)
at-fresh x = Raw.app (Raw.var fzero) (Raw.shift x)

equality : Nat → Native.Term n → Native.Term n → Native.Term n → Native.Term n
equality k A x y = Raw.pi (motive k A) (arrow (at-fresh x) (at-fresh y))

reflexivity : Nat → Native.Term n → Native.Term n → Native.Term n
reflexivity k A x = Raw.lam (motive k A) (Raw.lam (at-fresh x) (Raw.var fzero))

transport-term : Native.Term n → Native.Term n → Native.Term n → Native.Term n
transport-term e P p = Raw.app (Raw.app e P) p

motive-sorted : {Γ : Native.Context n} {A : Native.Term n} (k : Nat)
  → Native.Typ Γ A (Raw.U a) → Native.Typ Γ (motive k A) (Raw.U (predicate-rank a))
motive-sorted k hA = arrow-sorted hA (Native.universe k)

fresh-typed : {Γ : Native.Context n} {A x : Native.Term n} (k : Nat)
  → Native.Typ Γ x A → Native.Typ (Native.extend Γ (motive k A)) (at-fresh x) (Raw.U k)
fresh-typed k hx = Native.application (Native.lookup-var fzero) (Sub.weakening hx)

equality-sorted : {Γ : Native.Context n} {A x y : Native.Term n} (k : Nat)
  → Native.Typ Γ A (Raw.U a) → Native.Typ Γ x A → Native.Typ Γ y A
  → Native.Typ Γ (equality k A x y) (Raw.U (equality-rank a k))
equality-sorted k hA hx hy = Native.product (motive-sorted k hA)
  (arrow-sorted (fresh-typed k hx) (fresh-typed k hy))

reflexivity-typed : {Γ : Native.Context n} {A x : Native.Term n} (k : Nat)
  → Native.Typ Γ A (Raw.U a) → Native.Typ Γ x A
  → Native.Typ Γ (reflexivity k A x) (equality k A x x)
reflexivity-typed k hA hx = Native.abstraction (motive-sorted k hA)
  (Native.abstraction (fresh-typed k hx) (Native.lookup-var fzero))

private
  specialize-type : (x y P : Native.Term n)
    → Raw.substitute (arrow (at-fresh x) (at-fresh y)) P ≡ arrow (Raw.app P x) (Raw.app P y)
  specialize-type x y P = cong₂ Raw.pi
    (cong (Raw.app P) (Algebra.substitute-shift x P))
    (Algebra.replace-shift (Raw.single P) (at-fresh y)
      ∙ cong Raw.shift (cong (Raw.app P) (Algebra.substitute-shift y P)))

specialize : {Γ : Native.Context n} {A x y e P : Native.Term n} (k : Nat)
  → Native.Typ Γ e (equality k A x y) → Native.Typ Γ P (motive k A)
  → Native.Typ Γ (Raw.app e P) (arrow (Raw.app P x) (Raw.app P y))
specialize {Γ = Γ} {x = x} {y} {P = P} k he hP = subst (Native.Typ Γ _)
  (specialize-type x y P) (Native.application he hP)

transport-typed : {Γ : Native.Context n} {A x y e P p : Native.Term n} (k : Nat)
  → Native.Typ Γ e (equality k A x y) → Native.Typ Γ P (motive k A)
  → Native.Typ Γ p (Raw.app P x) → Native.Typ Γ (transport-term e P p) (Raw.app P y)
transport-typed k he hP hp = arrow-apply (specialize k he hP) hp

transport-reflexivity : (k : Nat) (A x P p : Native.Term n)
  → Raw.Steps (transport-term (reflexivity k A x) P p) p
transport-reflexivity k A x P p = Raw.next (Raw.app-left Raw.beta) (Raw.next Raw.beta Raw.done)

arrow-replace : {m : Nat} (σ : FiniteSyntax.Fin m → Native.Term n) (A B : Native.Term m)
  → Raw.replace σ (arrow A B) ≡ arrow (Raw.replace σ A) (Raw.replace σ B)
arrow-replace σ A B = cong (Raw.pi (Raw.replace σ A)) (Algebra.replace-shift σ B)

motive-replace : {m : Nat} (σ : FiniteSyntax.Fin m → Native.Term n) (k : Nat) (A : Native.Term m)
  → Raw.replace σ (motive k A) ≡ motive k (Raw.replace σ A)
motive-replace σ k A = refl

equality-replace : {m : Nat} (σ : FiniteSyntax.Fin m → Native.Term n) (k : Nat) (A x y : Native.Term m)
  → Raw.replace σ (equality k A x y)
    ≡ equality k (Raw.replace σ A) (Raw.replace σ x) (Raw.replace σ y)
equality-replace σ k A x y = cong (Raw.pi (motive k (Raw.replace σ A)))
  (arrow-replace (Raw.liftSubstitution σ) (at-fresh x) (at-fresh y)
    ∙ cong₂ arrow (cong (Raw.app (Raw.var fzero)) (Algebra.replace-shift σ x))
      (cong (Raw.app (Raw.var fzero)) (Algebra.replace-shift σ y)))

equality-rename : {m : Nat} (ρ : FiniteSyntax.Fin m → FiniteSyntax.Fin n) (k : Nat) (A x y : Native.Term m)
  → Raw.rename ρ (equality k A x y) ≡ equality k (Raw.rename ρ A) (Raw.rename ρ x) (Raw.rename ρ y)
equality-rename ρ k A x y = sym (Algebra.replace-renaming ρ (equality k A x y))
  ∙ equality-replace (λ i → Raw.var (ρ i)) k A x y
  ∙ (λ i → equality k (Algebra.replace-renaming ρ A i) (Algebra.replace-renaming ρ x i) (Algebra.replace-renaming ρ y i))

arrow-rename : {m : Nat} (ρ : FiniteSyntax.Fin m → FiniteSyntax.Fin n) (A B : Native.Term m)
  → Raw.rename ρ (arrow A B) ≡ arrow (Raw.rename ρ A) (Raw.rename ρ B)
arrow-rename ρ A B = cong (Raw.pi (Raw.rename ρ A)) (Algebra.rename-shift ρ B)

weaken-arrow : {Γ : Native.Context n} {D A B f : Native.Term n}
  → Native.Typ Γ f (arrow A B)
  → Native.Typ (Native.extend Γ D) (Raw.shift f) (arrow (Raw.shift A) (Raw.shift B))
weaken-arrow {Γ = Γ} {D} {A} {B} {f} hf = subst (Native.Typ (Native.extend Γ D) (Raw.shift f))
  (arrow-rename fsuc A B) (Sub.weakening hf)

transitivity : Nat → Native.Term n → Native.Term n → Native.Term n → Native.Term n → Native.Term n
transitivity k A x e d = Raw.lam (motive k A) (Raw.lam (at-fresh x)
  (Raw.app (Raw.shift (Raw.app (Raw.shift d) (Raw.var fzero)))
    (Raw.app (Raw.shift (Raw.app (Raw.shift e) (Raw.var fzero))) (Raw.var fzero))))

transitivity-typed : {Γ : Native.Context n} {A x y z e d : Native.Term n} (k : Nat)
  → Native.Typ Γ A (Raw.U a) → Native.Typ Γ x A
  → Native.Typ Γ e (equality k A x y) → Native.Typ Γ d (equality k A y z)
  → Native.Typ Γ (transitivity k A x e d) (equality k A x z)
transitivity-typed {Γ = Γ} {A} {x} {y} {z} {e} {d} k hA hx he hd =
  Native.abstraction (motive-sorted k hA) (Native.abstraction (fresh-typed k hx)
    (arrow-apply (weaken-arrow second) (arrow-apply (weaken-arrow first) (Native.lookup-var fzero))))
  where
  ΓP = Native.extend Γ (motive k A)
  he′ : Native.Typ ΓP (Raw.shift e) (equality k (Raw.shift A) (Raw.shift x) (Raw.shift y))
  he′ = subst (Native.Typ ΓP (Raw.shift e)) (equality-rename fsuc k A x y) (Sub.weakening he)
  hd′ : Native.Typ ΓP (Raw.shift d) (equality k (Raw.shift A) (Raw.shift y) (Raw.shift z))
  hd′ = subst (Native.Typ ΓP (Raw.shift d)) (equality-rename fsuc k A y z) (Sub.weakening hd)
  first : Native.Typ ΓP (Raw.app (Raw.shift e) (Raw.var fzero)) (arrow (at-fresh x) (at-fresh y))
  first = specialize k he′ (Native.lookup-var fzero)
  second : Native.Typ ΓP (Raw.app (Raw.shift d) (Raw.var fzero)) (arrow (at-fresh y) (at-fresh z))
  second = specialize k hd′ (Native.lookup-var fzero)
