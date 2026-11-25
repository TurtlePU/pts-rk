{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralPrograms where

-- Ordinary applicative programs over the literal catalogue. Variables are
-- retained only for generic open assembly; closed programs have no extra atom.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import NativeTyping as N
import NativeSubstitution as Sub
import NativeAlgebra as A
import NativeLeibniz as L
import NativeCombinators as NC
import DependentCombinatoryReadback as Read
import NativeLiteralCatalogue as At
import NativeApplicativeHilbert as H
import NativeInversion as Inv
import NativePreservation as Pres
import NativeConfluence as Conf
import BoundedReduction as R
private variable n : Nat

data Code (n : Nat) : Set where
  universe : Nat → Code n
  atom : At.Label → Code n
  free : Fin n → Code n
  apply : Code n → Code n → Code n

expand : Code n → N.Term n
expand (universe r) = R.U r
expand (atom h) = At.subject h
expand (free i) = R.var i
expand (apply f x) = R.app (expand f) (expand x)

closed : Code zero → At.Theory.Code
closed (universe r) = At.Theory.universe r
closed (atom h) = At.Theory.atom h
closed (free ())
closed (apply f x) = At.Theory.apply (closed f) (closed x)

closed-agrees : (t : Code zero) → At.Theory.expand (closed t) ≡ expand t
closed-agrees (universe r) = refl
closed-agrees (atom h) = refl
closed-agrees (free ())
closed-agrees (apply f x) = cong₂ R.app (closed-agrees f) (closed-agrees x)

constant : (a b : Nat) → Code n → Code n → Code n → Code n
constant a b D E t = apply (apply (apply (atom (At.K1 b a)) E) D) t

private
  K₁ : (a : Nat) → N.Term n → N.Term n
  K₁ a B = R.pi (R.U a) (L.arrow (R.shift B) (L.arrow (R.var fzero) (R.shift B)))
  K₂ : N.Term n → N.Term n → N.Term n
  K₂ A B = L.arrow B (L.arrow A B)
  specialize₂ : (a : Nat) (A B : N.Term n)
    → R.substitute (L.arrow (R.shift B) (L.arrow (R.var fzero) (R.shift B))) A ≡ K₂ A B
  specialize₂ a A B = L.arrow-replace (R.single A) (R.shift B) (L.arrow (R.var fzero) (R.shift B))
    ∙ cong₂ L.arrow (A.substitute-shift B A)
      (L.arrow-replace (R.single A) (R.var fzero) (R.shift B)
        ∙ cong (L.arrow A) (A.substitute-shift B A))

constant-typed : {Γ : N.Context n} {D E t : Code n} (a b : Nat)
  → N.Typ Γ (expand D) (R.U a) → N.Typ Γ (expand E) (R.U b)
  → N.Typ Γ (expand t) (expand E)
  → N.Typ Γ (expand (constant a b D E t)) (L.arrow (expand D) (expand E))
constant-typed {Γ = Γ} {D} {E} {t} a b hD hE ht = L.arrow-apply second ht
  where
  first : N.Typ Γ (R.app (At.subject (At.K1 b a)) (expand E)) (K₁ a (expand E))
  first = subst (N.Typ Γ _)
    (sym (cong (R.pi (R.U a))
      (cong (R.pi (R.shift (expand E)))
        (L.arrow-rename fsuc (R.var fzero) (R.shift (expand E))))))
    (N.application (At.scheme-typed Γ (At.K1 b a)) hE)
  second : N.Typ Γ (R.app (R.app (At.subject (At.K1 b a)) (expand E)) (expand D))
    (K₂ (expand D) (expand E))
  second = subst (N.Typ Γ _) (specialize₂ a (expand D) (expand E)) (N.application first hD)

constant-forward : (a b : Nat) (D E t : Code n)
  → R.Steps (expand (constant a b D E t)) (R.lam (expand D) (R.shift (expand t)))
constant-forward a b D E t = subst (R.Steps _)
  (cong (λ D′ → R.lam D′ (R.shift (expand t))) (A.substitute-shift (expand D) (expand t)))
  (R.next (R.app-left (R.app-left R.beta))
    (R.next (R.app-left R.beta) (R.next R.beta R.done)))


-- Apply a typed program using its actual forward lambda. Only the type is
-- converted; the raw applicative subject is retained throughout.
Typed : N.Context n → Code n → Set
Typed Γ t = Σ (N.Term _) (N.Typ Γ (expand t))

apply-forward : {Γ : N.Context n} {f x : Code n} {D : N.Term n}
  {body : N.Term (suc n)} {X : N.Term n}
  → N.WellFormed Γ → Typed Γ f → N.Typ Γ (expand x) X
  → R.Steps (expand f) (R.lam D body) → N.Beta X D
  → Typed Γ (apply f x)
apply-forward {Γ = Γ} {f} {x} {D} {body} wf (T , hf) hx forward equal
  with Inv.lam-inversion (Pres.subject-reductions wf hf forward)
... | a , B , hD , hbody , p = R.substitute B (expand x) , N.application
  (N.conversion hf (N.product hD (snd (Pres.type-correct (N.wf-extend wf hD) hbody)))
    (N.beta-sym p)) (N.conversion hx hD equal)

retype-forward : {Γ : N.Context n} {t : Code n} {u A : N.Term n}
  → N.WellFormed Γ → Typed Γ t → N.Typ Γ u A
  → R.Steps (expand t) u → N.Typ Γ (expand t) A
retype-forward wf (T , ht) hu forward = N.conversion ht
  (snd (Pres.type-correct wf hu))
  (Pres.type-stability wf ht hu (Conf.steps-beta forward))

arrow : (a b : Nat) → Code n → Code n → Code n
arrow a b D E = apply (apply (atom (At.P1 a b)) D)
  (constant a zero D (universe b) E)

arrow-typed : {Γ : N.Context n} {D E : Code n} (a b : Nat)
  → N.Typ Γ (expand D) (R.U a) → N.Typ Γ (expand E) (R.U b)
  → N.Typ Γ (expand (arrow a b D E)) (R.U (max (suc a) b))
arrow-typed {Γ = Γ} {D} {E} a b hD hE = N.application
  (N.application (At.scheme-typed Γ (At.P1 a b)) hD)
  (constant-typed {D = D} {E = universe b} {t = E} a zero hD (N.universe b) hE)


opened-forward : {f D : N.Term n} {body : N.Term (suc n)}
  → R.Steps f (R.lam D body)
  → R.Steps (R.app (R.shift f) (R.var fzero)) body
opened-forward {body = body} p = R.steps-trans
  (R.steps-app (Read.rename-steps fsuc p) R.done)
  (subst (R.Steps _) (Read.opening-identity body) (R.next R.beta R.done))

arrow-forward : (a b : Nat) (D E : Code n)
  → R.Steps (expand (arrow a b D E)) (L.arrow (expand D) (expand E))
arrow-forward a b D E = R.steps-trans
  (NC.P-beta a b (expand D) (expand (constant a zero D (universe b) E)))
  (R.steps-pi R.done (opened-forward (constant-forward a zero D (universe b) E)))
