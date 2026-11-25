{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCodeHeight where

-- Structural height of the ACTUAL four-child annotated compiler output.
-- Literal payload size and the source-to-code translation are separate
-- obligations; no whole serialization/cost bound is claimed here.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Nat using (_+_; _·_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Maybe using (Maybe; just; nothing)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Sigma.Base using (_×_)
import CatalogueStages as St
import CombinatoryAnnotatedCode as A
import CombinatoryPrefixReannotation as P
import CombinatoryAnnotatedBracket as C
private module T = A.Syntax A.CatalogueAtom
private variable n m H : Nat

height : T.Code n → Nat
height (T.universe i) = zero
height (T.atom h) = zero
height (T.var i) = zero
height (T.application a b D E f x) = suc (max (height D) (max (height E) (max (height f) (height x))))

max-left : (a b : Nat) → a ≤ max a b
max-left zero b = zero-≤
max-left (suc a) zero = ≤-refl
max-left (suc a) (suc b) = suc-≤-suc (max-left a b)
max-right : (a b : Nat) → b ≤ max a b
max-right zero b = ≤-refl
max-right (suc a) zero = zero-≤
max-right (suc a) (suc b) = suc-≤-suc (max-right a b)
max-least : ∀ {a b c} → a ≤ c → b ≤ c → max a b ≤ c
max-least {zero} p q = q
max-least {suc a} {zero} p q = p
max-least {suc a} {suc b} {zero} p q = Empty.rec (¬-<-zero p)
max-least {suc a} {suc b} {suc c} p q = suc-≤-suc (max-least (pred-≤-pred p) (pred-≤-pred q))

rename-height : (ρ : Fin m → Fin n) (t : T.Code m) → height (T.rename ρ t) ≡ height t
rename-height ρ (T.universe i) = refl
rename-height ρ (T.atom h) = refl
rename-height ρ (T.var i) = refl
rename-height ρ (T.application a b D E f x) = cong suc
  (cong₂ max (rename-height ρ D) (cong₂ max (rename-height ρ E)
    (cong₂ max (rename-height ρ f) (rename-height ρ x))))

ArgumentsBound : P.Arguments n → Nat → Set
ArgumentsBound P.empty H = Unit
ArgumentsBound (P.snoc xs x) H = ArgumentsBound xs H × (height x ≤ H)

private
  Bounded : Nat → Maybe (T.Code n) → Set
  Bounded H nothing = Unit
  Bounded H (just t) = height t ≤ H

  choose-bound : {X : Set} (x : Maybe X) (f : X → Maybe (T.Code n))
    → (∀ a → Bounded H (f a)) → Bounded H (P.choose x f)
  choose-bound nothing f p = tt
  choose-bound (just x) f p = p x

  join-bound : (a b H : Nat) (D E f : Maybe (T.Code n)) (x : T.Code n)
    → Bounded H D → Bounded H E → Bounded H f → height x ≤ H
    → Bounded (suc H) (P.join a b D E f x)
  join-bound a b H nothing E f x pD pE pf px = tt
  join-bound a b H (just D) nothing f x pD pE pf px = tt
  join-bound a b H (just D) (just E) nothing x pD pE pf px = tt
  join-bound a b H (just D) (just E) (just f) x pD pE pf px =
    suc-≤-suc (max-least pD (max-least pE (max-least pf px)))

  annotate-bound : (h : P.Head) (xs : P.Arguments n) → ArgumentsBound xs H
    → Bounded (P.length xs + H) (P.annotate h xs)
  annotate-bound h P.empty p = zero-≤
  annotate-bound {H = H} h (P.snoc xs x) (ps , px) = choose-bound
    (P.position (P.arity (P.classifier h)) (P.length xs)) _ λ j →
    join-bound (St.domain-rank (P.ranks (P.classifier h)) j)
      (St.suffix-rank (P.ranks (P.classifier h)) (P.tail-rank (P.classifier h)) (fsuc j))
      (P.length xs + H) _ _ _ x
      (annotate-bound (P.domain (P.classifier h) j) xs ps)
      (annotate-bound (P.family (P.classifier h) j) xs ps)
      (annotate-bound h xs ps) (≤-trans px ≤SumRight)

  extract-bound : (d : T.Code n) (t : Maybe (T.Code n))
    → height d ≤ H → Bounded H t → height (P.extract d t) ≤ H
  extract-bound d nothing pd pt = pd
  extract-bound d (just t) pd pt = pt

prefix-height : (h : P.Head) (xs : P.Arguments n) → ArgumentsBound xs H
  → height (P.annotated h xs) ≤ P.length xs + H
prefix-height h xs p = extract-bound _ _ zero-≤ (annotate-bound h xs p)

-- Each application adds at most the five nodes of the fixed S prefix.
-- The additive constant covers the three-node K prefix at leaves.
compiler-bound : Nat → Nat → Nat
compiler-bound H d = d · 5 + (3 + H)

private
  bound-monotone : ∀ {H a b} → a ≤ b → compiler-bound H a ≤ compiler-bound H b
  bound-monotone p = ≤-+k (≤-·k p)
  bound-domain : (H d : Nat) → H ≤ compiler-bound H d
  bound-domain H d = ≤-trans (≤SumRight {k = 3}) ≤SumRight

open import Cubical.Tactics.NatSolver using (solveℕ!)
import CatalogueBasis as Basis

private
  compiler-step : (H d : Nat) → 5 + compiler-bound H d ≡ compiler-bound H (suc d)
  compiler-step H d = solveℕ!

compile-height : (cls : C.Classifiers) (Γ : C.Context n) (a : Nat) (D : T.Code n) (body : T.Code (suc n))
  → height D ≤ H → (∀ i → height (snd (Γ i)) ≤ H) → (∀ h → height (cls h) ≤ H)
  → height (C.compile cls Γ a D body) ≤ compiler-bound H (height body)
compile-height cls Γ a D (T.universe i) hD hΓ hcls =
  prefix-height (P.original (Basis.K zero a))
    (P.snoc (P.snoc (P.snoc P.empty (T.universe zero)) D) (T.universe i))
    (((tt , zero-≤) , hD) , zero-≤)
compile-height cls Γ a D (T.atom h) hD hΓ hcls =
  prefix-height (P.original (Basis.K (A.catalogue-rank h) a))
    (P.snoc (P.snoc (P.snoc P.empty (T.rename (λ ()) (cls h))) D) (T.atom h))
    (((tt , subst (_≤ _) (sym (rename-height (λ ()) (cls h))) (hcls h)) , hD) , zero-≤)
compile-height {H = H} cls Γ a D (T.var i) hD hΓ hcls = St.fin-cases
  (λ i → height (C.compile cls Γ a D (T.var i)) ≤ compiler-bound H zero) i
  (≤-trans (prefix-height (P.original (Basis.I1 a)) (P.snoc P.empty D) (tt , hD)) (2 , refl))
  (λ j → prefix-height (P.original (Basis.K (fst (Γ j)) a))
    (P.snoc (P.snoc (P.snoc P.empty (snd (Γ j))) D) (T.var j)) (((tt , hΓ j) , hD) , zero-≤))
compile-height {H = H} cls Γ a D (T.application b c E F f x) hD hΓ hcls =
  subst (height (C.compile cls Γ a D (T.application b c E F f x)) ≤_) (compiler-step H M)
    (prefix-height (P.original (Basis.S a b c))
      (P.snoc (P.snoc (P.snoc (P.snoc (P.snoc P.empty D)
        (C.compile cls Γ a D E)) (C.compile cls Γ a D F)) (C.compile cls Γ a D f)) (C.compile cls Γ a D x))
      (((((tt , ≤-trans hD (bound-domain H M))
        , raise (height E) (compile-height cls Γ a D E hD hΓ hcls) (max-left (height E) M₃))
        , raise (height F) (compile-height cls Γ a D F hD hΓ hcls)
          (≤-trans (max-left (height F) M₂) (max-right (height E) M₃)))
        , raise (height f) (compile-height cls Γ a D f hD hΓ hcls)
          (≤-trans (max-left (height f) (height x)) (≤-trans (max-right (height F) M₂) (max-right (height E) M₃))))
        , raise (height x) (compile-height cls Γ a D x hD hΓ hcls)
          (≤-trans (max-right (height f) (height x)) (≤-trans (max-right (height F) M₂) (max-right (height E) M₃)))))
  where
  M₂ = max (height f) (height x)
  M₃ = max (height F) M₂
  M = max (height E) M₃
  raise : (d : Nat) {z : Nat} → z ≤ compiler-bound H d → d ≤ M → z ≤ compiler-bound H M
  raise d p q = ≤-trans p (bound-monotone q)

classifier-height : (h : A.CatalogueAtom) → height (A.classifier-program h) ≡ zero
classifier-height (A.base (A.K a b)) = refl
classifier-height (A.base (A.P a b)) = refl
classifier-height (A.base (A.S a b c)) = refl
classifier-height (A.classifier h) = refl
classifier-height (A.stage s) = refl
classifier-height (A.I1 a) = refl
classifier-height (A.I6 a b) = refl
classifier-height (A.I7 a b) = refl
classifier-height (A.P3 a b c) = refl

compile-fixed-height : (Γ : C.Context n) (a : Nat) (D : T.Code n) (body : T.Code (suc n))
  → height D ≤ H → (∀ i → height (snd (Γ i)) ≤ H)
  → height (C.compile-fixed Γ a D body) ≤ compiler-bound H (height body)
compile-fixed-height Γ a D body hD hΓ = compile-height A.classifier-program Γ a D body hD hΓ
  (λ h → subst (_≤ _) (sym (classifier-height h)) zero-≤)
