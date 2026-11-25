{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryFullMeasure where

-- Counts all four recursive application children, including metadata. These
-- bounds justify future recursive metadata repair without appealing to an
-- erased-spine measure or an assumed bound on generated code.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Maybe using (just)
open import Cubical.Data.Nat using (_+_)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-refl; ≤-trans; ≤-sucℕ; suc-≤-suc; ≤-+-≤; ≤SumRight; ≤SumLeft; ≤<-trans; <-trans)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import CatalogueBasis as B
import CatalogueStages as St
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
import CombinatoryPrefixReannotation as P
import CombinatoryPrefixReannotationProofs as PP
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

size : T.Code n → Nat
size (T.universe i) = 1
size (T.atom h) = 1
size (T.var i) = 1
size (T.application a b D E f x) = suc (size D + (size E + (size f + size x)))

spine-size : P.Arguments n → Nat
spine-size P.empty = 1
spine-size (P.snoc xs x) = suc (spine-size xs + size x)

private
  app-lower : (a b : Nat) (D E f x : T.Code n) → suc (size f + size x) ≤ size (T.application a b D E f x)
  app-lower a b D E f x = suc-≤-suc (≤-trans
    (≤SumRight {n = size f + size x} {k = size E}) (≤SumRight {k = size D}))

spine-bounded : (h : P.Head) (xs : P.Arguments n) → P.length xs ≤ P.arity (P.classifier h)
  → spine-size xs ≤ size (P.annotated h xs)
spine-bounded h P.empty p = ≤-refl
spine-bounded h (P.snoc xs x) p with PP.position-bounded (P.arity (P.classifier h)) (P.length xs) p
... | j , pos , count with
  PP.annotate-complete (P.domain (P.classifier h) j) xs
    (subst (P.length xs ≤_) (sym (PP.domain-arity (P.classifier h) j ∙ count)) ≤-refl)
  | PP.annotate-complete (P.family (P.classifier h) j) xs
    (subst (P.length xs ≤_) (sym (PP.family-arity (P.classifier h) j ∙ cong suc count)) ≤-sucℕ)
... | D , de | E , ee = subst (spine-size (P.snoc xs x) ≤_) (cong size (sym shape))
    (≤-trans (suc-≤-suc (≤-+-≤ (spine-bounded h xs (≤-trans ≤-sucℕ p)) ≤-refl)) (app-lower a b D E f x))
  where
  a = St.domain-rank (P.ranks (P.classifier h)) j
  b = St.suffix-rank (P.ranks (P.classifier h)) (P.tail-rank (P.classifier h)) (fsuc j)
  f = P.annotated h xs
  step = λ j → P.join
    (St.domain-rank (P.ranks (P.classifier h)) j)
    (St.suffix-rank (P.ranks (P.classifier h)) (P.tail-rank (P.classifier h)) (fsuc j))
    (P.annotate (P.domain (P.classifier h) j) xs) (P.annotate (P.family (P.classifier h) j) xs) (P.annotate h xs) x
  success = cong (λ at → P.choose at step) pos
    ∙ cong₂ (λ D E → P.join a b D E (P.annotate h xs) x) de ee
    ∙ cong (λ f → P.join a b (just D) (just E) f x) (PP.annotate-exact h xs (≤-trans ≤-sucℕ p))
  shape : P.annotated h (P.snoc xs x) ≡ T.application a b D E f x
  shape = cong (P.extract (T.atom (P.label h))) success

private
  k-weight : Nat → Nat → Nat → Nat
  k-weight d e t = suc (suc (suc (1 + d) + e) + t)
  s-weight : Nat → Nat → Nat → Nat → Nat → Nat
  s-weight d e f g x = suc (suc (suc (suc (suc (1 + d) + e) + f) + g) + x)
  k-one : (d e t : Nat) → 1 < k-weight d e t
  k-one d e t = (2 + d + e + t) , solveℕ!
  i-one : (d : Nat) → 1 < suc (1 + d)
  i-one d = d , solveℕ!
  s-body : (d e f g x : Nat) → suc (e + (f + (g + x))) < s-weight d e f g x
  s-body d e f g x = (4 + d) , solveℕ!
  k-domain : (d e t : Nat) → e < k-weight d e t
  k-domain d e t = (3 + d + t) , solveℕ!
  s-domain : (d e f g x : Nat) → d < s-weight d e f g x
  s-domain d e f g x = (5 + e + f + g + x) , solveℕ!
  p-domain : (d f : Nat) → d < suc (suc (1 + d) + f)
  p-domain d f = (2 + f) , solveℕ!
  p-family : (d f : Nat) → f < suc (suc (1 + d) + f)
  p-family d f = (2 + d) , solveℕ!

  k-bounded : (a b : Nat) (D E t : T.Code n)
    → k-weight (size D) (size E) (size t) ≤ size (C.constant a b D E t)
  k-bounded a b D E t = spine-bounded (P.original (B.K a b))
    (P.snoc (P.snoc (P.snoc P.empty D) E) t) (1 , refl)

  s-bounded : (a b c : Nat) (D E F f x : T.Code n)
    → s-weight (size D) (size E) (size F) (size f) (size x) ≤ size (C.application a b c D E F f x)
  s-bounded a b c D E F f x = spine-bounded (P.original (B.S a b c))
    (P.snoc (P.snoc (P.snoc (P.snoc (P.snoc P.empty D) E) F) f) x) (1 , refl)

open import Cubical.Data.Nat.Order using (<≤-trans; <-weaken)

compile-body-smaller : (cls : C.Classifiers) (Γ : C.Context n) (a : Nat)
  (D : T.Code n) (body : T.Code (suc n)) → size body < size (C.compile cls Γ a D body)
compile-body-smaller cls Γ a D (T.universe i) = <≤-trans (k-one 1 (size D) 1)
  (k-bounded zero a (T.universe zero) D (T.universe i))
compile-body-smaller cls Γ a D (T.atom h) = <≤-trans
  (k-one (size (T.rename (λ ()) (cls h))) (size D) 1)
  (k-bounded (A.catalogue-rank h) a (T.rename (λ ()) (cls h)) D (T.atom h))
compile-body-smaller cls Γ a D (T.var i) = St.fin-cases
  (λ i → size (T.var i) < size (C.compile cls Γ a D (T.var i))) i
  (<≤-trans (i-one (size D)) (spine-bounded (P.original (B.I1 a)) (P.snoc P.empty D) (1 , refl)))
  (λ j → <≤-trans (k-one (size (snd (Γ j))) (size D) 1)
    (k-bounded (fst (Γ j)) a (snd (Γ j)) D (T.var j)))
compile-body-smaller cls Γ a D (T.application b c E F f x) =
  ≤-trans (suc-≤-suc (suc-≤-suc (≤-+-≤ (<-weaken (compile-body-smaller cls Γ a D E))
      (≤-+-≤ (<-weaken (compile-body-smaller cls Γ a D F))
        (≤-+-≤ (<-weaken (compile-body-smaller cls Γ a D f)) (<-weaken (compile-body-smaller cls Γ a D x)))))))
    (<≤-trans (s-body (size D) (size e) (size e′) (size f′) (size x′)) (s-bounded a b c D e e′ f′ x′))
  where
  e = C.compile cls Γ a D E
  e′ = C.compile cls Γ a D F
  f′ = C.compile cls Γ a D f
  x′ = C.compile cls Γ a D x

compile-domain-smaller : (cls : C.Classifiers) (Γ : C.Context n) (a : Nat)
  (D : T.Code n) (body : T.Code (suc n)) → size D < size (C.compile cls Γ a D body)
compile-domain-smaller cls Γ a D (T.universe i) = <≤-trans (k-domain 1 (size D) 1)
  (k-bounded zero a (T.universe zero) D (T.universe i))
compile-domain-smaller cls Γ a D (T.atom h) = <≤-trans
  (k-domain (size (T.rename (λ ()) (cls h))) (size D) 1)
  (k-bounded (A.catalogue-rank h) a (T.rename (λ ()) (cls h)) D (T.atom h))
compile-domain-smaller cls Γ a D (T.var i) = St.fin-cases
  (λ i → size D < size (C.compile cls Γ a D (T.var i))) i
  (<≤-trans (1 , refl) (spine-bounded (P.original (B.I1 a)) (P.snoc P.empty D) (1 , refl)))
  (λ j → <≤-trans (k-domain (size (snd (Γ j))) (size D) 1)
    (k-bounded (fst (Γ j)) a (snd (Γ j)) D (T.var j)))
compile-domain-smaller cls Γ a D (T.application b c E F f x) =
  <≤-trans (s-domain (size D) (size e) (size e′) (size f′) (size x′)) (s-bounded a b c D e e′ f′ x′)
  where
  e = C.compile cls Γ a D E
  e′ = C.compile cls Γ a D F
  f′ = C.compile cls Γ a D f
  x′ = C.compile cls Γ a D x

product-domain-smaller : (Γ : C.Context n) (a b : Nat) (D : T.Code n) (body : T.Code (suc n))
  → size D < size (Atom.product Γ a b D body)
product-domain-smaller Γ a b D body = <≤-trans (p-domain (size D) (size F))
  (spine-bounded (P.original (B.P a b)) (P.snoc (P.snoc P.empty D) F) (0 , refl))
  where F = C.compile-fixed Γ a D body

product-body-smaller : (Γ : C.Context n) (a b : Nat) (D : T.Code n) (body : T.Code (suc n))
  → size body < size (Atom.product Γ a b D body)
product-body-smaller Γ a b D body = <-trans (compile-body-smaller A.classifier-program Γ a D body)
  (<≤-trans (p-family (size D) (size F))
    (spine-bounded (P.original (B.P a b)) (P.snoc (P.snoc P.empty D) F) (0 , refl)))
  where F = C.compile-fixed Γ a D body

private
  domain-gap : (d e f x : Nat) → (e + f + x) + suc d ≡ suc (d + (e + (f + x)))
  domain-gap d e f x = solveℕ!
  family-gap : (d e f x : Nat) → (d + f + x) + suc e ≡ suc (d + (e + (f + x)))
  family-gap d e f x = solveℕ!
  function-gap : (d e f x : Nat) → (d + e + x) + suc f ≡ suc (d + (e + (f + x)))
  function-gap d e f x = solveℕ!
  argument-gap : (d e f x : Nat) → (d + e + f) + suc x ≡ suc (d + (e + (f + x)))
  argument-gap d e f x = solveℕ!

application-domain-smaller : (a b : Nat) (D E f x : T.Code n) → size D < size (T.application a b D E f x)
application-domain-smaller a b D E f x = (size E + size f + size x) , domain-gap (size D) (size E) (size f) (size x)

application-family-smaller : (a b : Nat) (D E f x : T.Code n) → size E < size (T.application a b D E f x)
application-family-smaller a b D E f x = (size D + size f + size x) , family-gap (size D) (size E) (size f) (size x)

application-function-smaller : (a b : Nat) (D E f x : T.Code n) → size f < size (T.application a b D E f x)
application-function-smaller a b D E f x = (size D + size E + size x) , function-gap (size D) (size E) (size f) (size x)

application-argument-smaller : (a b : Nat) (D E f x : T.Code n) → size x < size (T.application a b D E f x)
application-argument-smaller a b D E f x = (size D + size E + size f) , argument-gap (size D) (size E) (size f) (size x)

rename-size : ∀ {m n} (ρ : Fin m → Fin n) (t : T.Code m) → size (T.rename ρ t) ≡ size t
rename-size ρ (T.universe i) = refl
rename-size ρ (T.atom h) = refl
rename-size ρ (T.var i) = refl
rename-size ρ (T.application a b D E f x) = cong suc
  (cong₂ _+_ (rename-size ρ D) (cong₂ _+_ (rename-size ρ E) (cong₂ _+_ (rename-size ρ f) (rename-size ρ x))))
