{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLeibnizLowering where

-- Lower ranked Leibniz equality by wrapping each low-rank predicate in an
-- arrow from an explicitly inhabited type. This is an ORIGINAL typed term,
-- not cumulativity or equality reflection. It controls predicate ranks in a
-- rank-indexed Church law interface; it does not itself realize that interface.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty
open import NativeLeibniz
import NativeTyping as N
import NativeSubstitution as Sub
import NativeAlgebra as Algebra
import NativeConfluence as Confluence
import NativeIdentityCatalogue as Identity
import BoundedReduction as R
private variable n a r k : Nat

padding : N.Term n → N.Term n → N.Term n → N.Term n
padding A D P = R.lam A (arrow (R.shift D) (R.app (R.shift P) (R.var fzero)))

padding-typed : {Γ : N.Context n} {A D P : N.Term n} (k : Nat)
  → N.Typ Γ A (R.U a) → N.Typ Γ D (R.U r) → N.Typ Γ P (motive k A)
  → N.Typ Γ (padding A D P) (motive (max (suc r) k) A)
padding-typed k hA hD hP = N.abstraction hA
  (arrow-sorted (Sub.weakening hD) (arrow-apply (weaken-arrow hP) (N.lookup-var fzero)))

padding-beta : (A D P x : N.Term n)
  → R.Steps (R.app (padding A D P) x) (arrow D (R.app P x))
padding-beta A D P x = subst (R.Steps _)
  (arrow-replace (R.single x) (R.shift D) (R.app (R.shift P) (R.var fzero))
    ∙ cong₂ arrow (Algebra.substitute-shift D x)
      (cong (λ f → R.app f x) (Algebra.substitute-shift P x))) (R.next R.beta R.done)

lower-use : N.Term n → N.Term n → N.Term n → N.Term n → N.Term n → N.Term n → N.Term n
lower-use A D d e P p = R.app (transport-term e (padding A D P) (R.lam D (R.shift p))) d

lower-use-typed : {Γ : N.Context n} {A D d x y e P p : N.Term n} (k : Nat)
  → N.Typ Γ A (R.U a) → N.Typ Γ D (R.U r) → N.Typ Γ d D
  → N.Typ Γ x A → N.Typ Γ y A
  → N.Typ Γ e (equality (max (suc r) k) A x y)
  → N.Typ Γ P (motive k A) → N.Typ Γ p (R.app P x)
  → N.Typ Γ (lower-use A D d e P p) (R.app P y)
lower-use-typed {Γ = Γ} {A} {D} {d} {x} {y} {e} {P} {p} k hA hD hd hx hy he hP hp =
  arrow-apply (N.conversion
    (transport-typed _ he (padding-typed k hA hD hP)
      (N.conversion (N.abstraction hD (Sub.weakening hp))
        (arrow-apply (padding-typed k hA hD hP) hx)
        (N.beta-sym (Confluence.steps-beta (padding-beta A D P x)))))
    (arrow-sorted hD (arrow-apply hP hy))
    (Confluence.steps-beta (padding-beta A D P y))) hd

lower : Nat → N.Term n → N.Term n → N.Term n → N.Term n → N.Term n → N.Term n
lower k A D d x e = R.lam (motive k A) (R.lam (at-fresh x)
  (lower-use (R.shift (R.shift A)) (R.shift (R.shift D)) (R.shift (R.shift d))
    (R.shift (R.shift e)) (R.var (fsuc fzero)) (R.var fzero)))

lower-typed : {Γ : N.Context n} {A D d x y e : N.Term n} (k : Nat)
  → N.Typ Γ A (R.U a) → N.Typ Γ D (R.U r) → N.Typ Γ d D
  → N.Typ Γ x A → N.Typ Γ y A
  → N.Typ Γ e (equality (max (suc r) k) A x y)
  → N.Typ Γ (lower k A D d x e) (equality k A x y)
lower-typed {r = r} {Γ = Γ} {A} {D} {d} {x} {y} {e} k hA hD hd hx hy he =
  N.abstraction (motive-sorted k hA) (N.abstraction (fresh-typed k hx)
    (lower-use-typed k (Sub.weakening (Sub.weakening hA))
      (Sub.weakening (Sub.weakening hD)) (Sub.weakening (Sub.weakening hd))
      (Sub.weakening (Sub.weakening hx)) (Sub.weakening (Sub.weakening hy))
      he₂ (weaken-arrow hP₁) (N.lookup-var fzero)))
  where
  q = max (suc r) k
  ΓP = N.extend Γ (motive k A)
  ΓPp = N.extend ΓP (at-fresh x)
  he₁ : N.Typ ΓP (R.shift e) (equality q (R.shift A) (R.shift x) (R.shift y))
  he₁ = subst (N.Typ ΓP (R.shift e)) (equality-rename fsuc q A x y) (Sub.weakening he)
  he₂ : N.Typ ΓPp (R.shift (R.shift e))
    (equality q (R.shift (R.shift A)) (R.shift (R.shift x)) (R.shift (R.shift y)))
  he₂ = subst (N.Typ ΓPp (R.shift (R.shift e)))
    (equality-rename fsuc q (R.shift A) (R.shift x) (R.shift y)) (Sub.weakening he₁)
  hP₁ : N.Typ ΓP (R.var fzero) (motive k (R.shift A))
  hP₁ = subst (N.Typ ΓP (R.var fzero)) (arrow-rename fsuc A (R.U k)) (N.lookup-var fzero)

-- Explicit inhabited types at every rank; no universe subtyping is used.
unit-type : (r : Nat) → N.Term n
unit-type zero = R.U zero
unit-type (suc r) = Identity.declared-type (Identity.I1 r)
unit-value : (r : Nat) → N.Term n
unit-value zero = R.U zero
unit-value (suc r) = Identity.subject (Identity.I1 r)
unit-sorted : (Γ : N.Context n) (r : Nat) → N.Typ Γ (unit-type r) (R.U r)
unit-sorted Γ zero = N.universe zero
unit-sorted Γ (suc r) = Identity.scheme-sorted Γ (Identity.I1 r)
unit-typed : (Γ : N.Context n) (r : Nat) → N.Typ Γ (unit-value r) (unit-type r)
unit-typed Γ zero = N.universe zero
unit-typed Γ (suc r) = Identity.scheme-typed Γ (Identity.I1 r)

private
  max-below : ∀ {m n} → n ≤ m → max m n ≡ m
  max-below {zero} {zero} p = refl
  max-below {zero} {suc n} p = Cubical.Data.Empty.rec (¬-<-zero p)
  max-below {suc m} {zero} p = refl
  max-below {suc m} {suc n} p = cong suc (max-below (pred-≤-pred p))

lower-to : (q k : Nat) → N.Term n → N.Term n → N.Term n → N.Term n
lower-to zero k A x e = e
lower-to (suc r) k A x e = lower k A (unit-type r) (unit-value r) x e

lower-to-typed : {Γ : N.Context n} {A x y e : N.Term n} (q k : Nat)
  → k ≤ q → N.Typ Γ A (R.U a) → N.Typ Γ x A → N.Typ Γ y A
  → N.Typ Γ e (equality q A x y)
  → N.Typ Γ (lower-to q k A x e) (equality k A x y)
lower-to-typed zero zero p hA hx hy he = he
lower-to-typed zero (suc k) p hA hx hy he = Cubical.Data.Empty.rec (¬-<-zero p)
lower-to-typed {Γ = Γ} {A} {x} {y} {e} (suc r) k p hA hx hy he =
  lower-typed k hA (unit-sorted Γ r) (unit-typed Γ r) hx hy
    (subst (λ j → N.Typ Γ e (equality j A x y)) (sym (max-below p)) he)

import NativeLeibnizCongruence as Congruence

lower-use-reflexivity : (q : Nat) (A D d x P p : N.Term n)
  → R.Steps (lower-use A D d (reflexivity q A x) P p) p
lower-use-reflexivity q A D d x P p = R.steps-trans
  (R.steps-app (transport-reflexivity q A x (padding A D P) (R.lam D (R.shift p))) R.done)
  (subst (R.Steps _) (Algebra.substitute-shift p d) (R.next R.beta R.done))

lower-reflexivity : (q k : Nat) (A D d x : N.Term n)
  → R.Steps (lower k A D d x (reflexivity q A x)) (reflexivity k A x)
lower-reflexivity q k A D d x = subst (λ e → R.Steps
      (R.lam (motive k A) (R.lam (at-fresh x)
        (lower-use (R.shift (R.shift A)) (R.shift (R.shift D)) (R.shift (R.shift d))
          e (R.var (fsuc fzero)) (R.var fzero)))) (reflexivity k A x))
    (sym shifted)
    (R.steps-lam R.done (R.steps-lam R.done
      (lower-use-reflexivity q (R.shift (R.shift A)) (R.shift (R.shift D))
        (R.shift (R.shift d)) (R.shift (R.shift x)) (R.var (fsuc fzero)) (R.var fzero))))
  where
  shifted : R.shift (R.shift (reflexivity q A x))
    ≡ reflexivity q (R.shift (R.shift A)) (R.shift (R.shift x))
  shifted = cong R.shift (Congruence.reflexivity-rename fsuc q A x)
    ∙ Congruence.reflexivity-rename fsuc q (R.shift A) (R.shift x)

lower-to-reflexivity : (q k : Nat) → k ≤ q → (A x : N.Term n)
  → R.Steps (lower-to q k A x (reflexivity q A x)) (reflexivity k A x)
lower-to-reflexivity zero zero p A x = R.done
lower-to-reflexivity zero (suc k) p A x = Cubical.Data.Empty.rec (¬-<-zero p)
lower-to-reflexivity (suc r) k p A x = lower-reflexivity (suc r) k A (unit-type r) (unit-value r) x
