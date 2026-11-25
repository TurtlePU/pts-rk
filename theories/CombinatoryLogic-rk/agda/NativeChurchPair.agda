{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchPair where

-- Ordinary predicative Church pairing with an explicit elimination rank.
-- No product primitive, eta, or unranked polymorphism is added to PTS-rk.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc; Fin)
import NativeTyping as N
import NativeSubstitution as Sub
import NativeAlgebra as Algebra
import NativeLeibniz as L
import BoundedReduction as R
private variable n m a b : Nat

continuation : N.Term n → N.Term n → N.Term n → N.Term n
continuation A B X = L.arrow A (L.arrow B X)
continuation-rank : Nat → Nat → Nat → Nat
continuation-rank a b q = max (suc a) (max (suc b) q)

pair-type : Nat → N.Term n → N.Term n → N.Term n
pair-type q A B = R.pi (R.U q)
  (L.arrow (continuation (R.shift A) (R.shift B) (R.var fzero)) (R.var fzero))
pair-rank : Nat → Nat → Nat → Nat
pair-rank a b q = max 1 (max (suc (continuation-rank a b q)) q)

pair : Nat → N.Term n → N.Term n → N.Term n → N.Term n → N.Term n
pair q A B e d = R.lam (R.U q)
  (R.lam (continuation (R.shift A) (R.shift B) (R.var fzero))
    (R.app (R.app (R.var fzero) (R.shift (R.shift e))) (R.shift (R.shift d))))
eliminate : N.Term n → N.Term n → N.Term n → N.Term n
eliminate p X k = R.app (R.app p X) k

continuation-replace : (σ : Fin m → N.Term n) (A B X : N.Term m)
  → R.replace σ (continuation A B X)
    ≡ continuation (R.replace σ A) (R.replace σ B) (R.replace σ X)
continuation-replace σ A B X = L.arrow-replace σ A (L.arrow B X)
  ∙ cong (L.arrow (R.replace σ A)) (L.arrow-replace σ B X)

continuation-rename : (ρ : Fin m → Fin n) (A B X : N.Term m)
  → R.rename ρ (continuation A B X)
    ≡ continuation (R.rename ρ A) (R.rename ρ B) (R.rename ρ X)
continuation-rename ρ A B X = L.arrow-rename ρ A (L.arrow B X)
  ∙ cong (L.arrow (R.rename ρ A)) (L.arrow-rename ρ B X)

continuation-sorted : {Γ : N.Context n} {A B X : N.Term n} (q : Nat)
  → N.Typ Γ A (R.U a) → N.Typ Γ B (R.U b) → N.Typ Γ X (R.U q)
  → N.Typ Γ (continuation A B X) (R.U (continuation-rank a b q))
continuation-sorted q hA hB hX = L.arrow-sorted hA (L.arrow-sorted hB hX)

pair-sorted : {Γ : N.Context n} {A B : N.Term n} (q : Nat)
  → N.Typ Γ A (R.U a) → N.Typ Γ B (R.U b)
  → N.Typ Γ (pair-type q A B) (R.U (pair-rank a b q))
pair-sorted q hA hB = N.product (N.universe q)
  (L.arrow-sorted (continuation-sorted q (Sub.weakening hA) (Sub.weakening hB)
    (N.lookup-var fzero)) (N.lookup-var fzero))

pair-typed : {Γ : N.Context n} {A B e d : N.Term n} (q : Nat)
  → N.Typ Γ A (R.U a) → N.Typ Γ B (R.U b) → N.Typ Γ e A → N.Typ Γ d B
  → N.Typ Γ (pair q A B e d) (pair-type q A B)
pair-typed {Γ = Γ} {A} {B} {e} {d} q hA hB he hd =
  N.abstraction (N.universe q)
    (N.abstraction (continuation-sorted q (Sub.weakening hA) (Sub.weakening hB) (N.lookup-var fzero))
      (L.arrow-apply (L.arrow-apply hk (Sub.weakening (Sub.weakening he))) (Sub.weakening (Sub.weakening hd))))
  where
  K = continuation (R.shift A) (R.shift B) (R.var fzero)
  Ξ = N.extend (N.extend Γ (R.U q)) K
  hk : N.Typ Ξ (R.var fzero)
    (continuation (R.shift (R.shift A)) (R.shift (R.shift B)) (R.var (fsuc fzero)))
  hk = subst (N.Typ Ξ (R.var fzero))
    (continuation-rename fsuc (R.shift A) (R.shift B) (R.var fzero)) (N.lookup-var fzero)

specialized-type : (A B X : N.Term n)
  → R.substitute (L.arrow (continuation (R.shift A) (R.shift B) (R.var fzero)) (R.var fzero)) X
    ≡ L.arrow (continuation A B X) X
specialized-type A B X = L.arrow-replace (R.single X)
  (continuation (R.shift A) (R.shift B) (R.var fzero)) (R.var fzero)
  ∙ cong (λ K → L.arrow K X)
    (continuation-replace (R.single X) (R.shift A) (R.shift B) (R.var fzero)
      ∙ cong₂ (λ D E → continuation D E X) (Algebra.substitute-shift A X) (Algebra.substitute-shift B X))

eliminate-typed : {Γ : N.Context n} {A B p X k : N.Term n} (q : Nat)
  → N.Typ Γ p (pair-type q A B) → N.Typ Γ X (R.U q)
  → N.Typ Γ k (continuation A B X) → N.Typ Γ (eliminate p X k) X
eliminate-typed {Γ = Γ} {A} {B} {p} {X} q hp hX hk = L.arrow-apply
  (subst (N.Typ Γ (R.app p X)) (specialized-type A B X) (N.application hp hX)) hk

eliminate-beta : (q : Nat) (A B e d X k : N.Term n)
  → R.Steps (eliminate (pair q A B e d) X k) (R.app (R.app k e) d)
eliminate-beta q A B e d X k = R.steps-trans (R.steps-app first R.done)
  (subst (R.Steps _) (cong₂ (λ u v → R.app (R.app k u) v)
    (Algebra.substitute-shift e k) (Algebra.substitute-shift d k)) (R.next R.beta R.done))
  where
  K = continuation (R.shift A) (R.shift B) (R.var fzero)
  body = R.app (R.app (R.var fzero) (R.shift (R.shift e))) (R.shift (R.shift d))
  domain : R.substitute K X ≡ continuation A B X
  domain = continuation-replace (R.single X) (R.shift A) (R.shift B) (R.var fzero)
    ∙ cong₂ (λ U V → continuation U V X) (Algebra.substitute-shift A X) (Algebra.substitute-shift B X)
  child : (t : N.Term _) → R.replace (R.liftSubstitution (R.single X)) (R.shift (R.shift t)) ≡ R.shift t
  child t = Algebra.replace-shift (R.single X) (R.shift t) ∙ cong R.shift (Algebra.substitute-shift t X)
  first : R.Steps (R.app (pair q A B e d) X)
    (R.lam (continuation A B X) (R.app (R.app (R.var fzero) (R.shift e)) (R.shift d)))
  first = subst (R.Steps _) (cong₂ R.lam domain (cong₂ (λ u v → R.app (R.app (R.var fzero) u) v) (child e) (child d)))
    (R.next R.beta R.done)

select-left select-right : N.Term n → N.Term n → N.Term n
select-left A B = R.lam A (R.lam (R.shift B) (R.var (fsuc fzero)))
select-right A B = R.lam A (R.lam (R.shift B) (R.var fzero))

select-left-typed : {Γ : N.Context n} {A B : N.Term n}
  → N.Typ Γ A (R.U a) → N.Typ Γ B (R.U b)
  → N.Typ Γ (select-left A B) (continuation A B A)
select-left-typed {Γ = Γ} {A} {B} hA hB = N.abstraction hA
  (subst (N.Typ (N.extend Γ A) (R.lam (R.shift B) (R.var (fsuc fzero))))
    (sym (L.arrow-rename fsuc B A))
    (N.abstraction (Sub.weakening hB) (N.lookup-var (fsuc fzero))))

select-right-typed : {Γ : N.Context n} {A B : N.Term n}
  → N.Typ Γ A (R.U a) → N.Typ Γ B (R.U b)
  → N.Typ Γ (select-right A B) (continuation A B B)
select-right-typed {Γ = Γ} {A} {B} hA hB = N.abstraction hA
  (subst (N.Typ (N.extend Γ A) (R.lam (R.shift B) (R.var fzero)))
    (sym (L.arrow-rename fsuc B B))
    (N.abstraction (Sub.weakening hB) (N.lookup-var fzero)))

select-left-beta : (A B e d : N.Term n)
  → R.Steps (R.app (R.app (select-left A B) e) d) e
select-left-beta A B e d = subst (R.Steps _) (Algebra.substitute-shift e d)
  (R.next (R.app-left R.beta) (R.next R.beta R.done))
select-right-beta : (A B e d : N.Term n)
  → R.Steps (R.app (R.app (select-right A B) e) d) d
select-right-beta A B e d = R.next (R.app-left R.beta) (R.next R.beta R.done)
