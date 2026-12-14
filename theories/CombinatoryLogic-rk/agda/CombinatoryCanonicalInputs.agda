{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCanonicalInputs where

-- The annotated hereditary algorithm opens more source children than erased
-- Strong: S's annotation families are opened as well. These proof-side input
-- certificates record actual compiler/product constructors and recursively normal
-- bodies. Their exact executable views follow from HereditaryViews.
-- All programs remain in the same binder-free annotated Code grammar.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Data.Maybe using (just; nothing)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryAnnotatedBracketProofs as CP
import CombinatoryCanonicalAtoms as Atoms
import CombinatoryHereditary as H
import CombinatoryHereditaryViews as V
import CombinatoryRawBracket as Raw
import DependentBracketImages as I
import DependentStrongImages as S
import DependentCombinatoryMachine as M
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

mutual
  data Normal {n : Nat} : T.Code n → Set where
    universe : (i : Nat) → Normal (T.universe i)
    neutral : {t : T.Code n} → Neutral t → Normal t
    function : (Γ : C.Context n) (a : Nat) (D : T.Code n) (body : T.Code (suc n))
      → Normal D → Normal body → Normal (C.compile-fixed Γ a D body)
    product : (Γ : C.Context n) (a b : Nat) (D : T.Code n) (body : T.Code (suc n))
      → Normal D → Normal body → Normal (Atoms.product Γ a b D body)

  data Neutral {n : Nat} : T.Code n → Set where
    free : (i : Fin n) → Neutral (T.var i)
    application : {a b : Nat} {D E f x : T.Code n}
      → Neutral f → Normal x → Neutral (T.application a b D E f x)

mutual
  strong : {t : T.Code n} → Normal t → S.Strong (Raw.erase t)
  strong (universe i) = S.universe i
  strong (neutral nf) = S.neutral (neutral-strong nf)
  strong (function Γ a D body nD nb) = S.function
    (CP.compiles-to-image A.classifier-program Γ a D body) (strong nD) (strong nb)
  strong (product Γ a b D body nD nb) = S.product a b
    (CP.compiles-to-image A.classifier-program Γ a D body) (strong nD) (strong nb)

  neutral-strong : {t : T.Code n} → Neutral t → S.Neutral (Raw.erase t)
  neutral-strong (free i) = S.free i
  neutral-strong (application nf nx) = S.application (neutral-strong nf) (strong nx)

compile : (Γ : C.Context n) (a : Nat) (D : T.Code n) (body : T.Code (suc n))
  → Normal D → Normal body → Normal (C.compile-fixed Γ a D body)
compile = function

make-product : (Γ : C.Context n) (a b : Nat) (D : T.Code n) (body : T.Code (suc n))
  → Normal D → Normal body → Normal (Atoms.product Γ a b D body)
make-product = product

-- Different certificates never change the normal native readback. This is a
-- semantic coherence theorem, not definitional equality of arbitrary records.
readback-independent : {t : T.Code n} (p q : Normal t)
  → S.readback (strong p) ≡ S.readback (strong q)
readback-independent p q = S.readback-independent (strong p) (strong q)

open import Cubical.Data.Nat using (_+_)
open import Cubical.Data.Nat.Order using (_<_; <-trans)
open import Cubical.Tactics.NatSolver

private
  k-gap : (a t x : Nat) → 3 + t + x + suc a ≡ suc (suc (suc (1 + t) + a) + x)
  k-gap a t x = solveℕ!

  s-gap : (a b c f g : Nat)
    → 5 + b + c + f + g + suc a ≡ suc (suc (suc (suc (suc (1 + a) + b) + c) + f) + g)
  s-gap a b c f g = solveℕ!

  p-left-gap : (a f : Nat) → 2 + f + suc a ≡ suc (suc (1 + a) + f)
  p-left-gap a f = solveℕ!

  p-right-gap : (a f : Nat) → 2 + a + suc f ≡ suc (suc (1 + a) + f)
  p-right-gap a f = solveℕ!

-- Domains traversed by the worker are real combinator arguments, hence are
-- counted by spine weight even though redundant app annotations are ignored.
image-domain-smaller : ∀ {m} {D f : I.Code m} {body : I.Code (suc m)}
  → I.Image D f body → I.nodes D < I.nodes f
image-domain-smaller (I.identity a) = 1 , refl
image-domain-smaller {D = D} (I.constant r a T t) =
  (3 + I.nodes T + I.nodes t) , k-gap (I.nodes D) (I.nodes T) (I.nodes t)
image-domain-smaller {D = D} (I.application a b c B C {f} {g} p q) =
  (5 + I.nodes B + I.nodes C + I.nodes f + I.nodes g) ,
    s-gap (I.nodes D) (I.nodes B) (I.nodes C) (I.nodes f) (I.nodes g)

private
  compare-weight : ∀ {m n} (s : T.Code m) (t : T.Code n)
    → I.nodes (Raw.erase s) < I.nodes (Raw.erase t) → H.weight s < H.weight t
  compare-weight s t = transport (λ i → sym (V.weight-erasure s) i < sym (V.weight-erasure t) i)

function-domain-smaller : {D f : T.Code n} {body : T.Code (suc n)}
  → I.Image (Raw.erase D) (Raw.erase f) (Raw.erase body) → H.weight D < H.weight f
function-domain-smaller {D = D} {f} p = compare-weight D f (image-domain-smaller p)

function-body-smaller : {D f : T.Code n} {body : T.Code (suc n)}
  → I.Image (Raw.erase D) (Raw.erase f) (Raw.erase body) → H.weight body < H.weight f
function-body-smaller {f = f} {body} p = compare-weight body f
  (subst (λ b → I.nodes b < I.nodes (Raw.erase f)) (I.open-exact p) (I.open-smaller p))

product-domain-smaller : (a b : Nat) {D F t : T.Code n}
  → Raw.erase t ≡ I._·_ (I._·_ (I.atom (M.p a b)) (Raw.erase D)) (Raw.erase F)
  → H.weight D < H.weight t
product-domain-smaller a b {D} {F} {t} shape = compare-weight D t
  (subst (λ x → I.nodes (Raw.erase D) < I.nodes x) (sym shape)
    ((2 + I.nodes (Raw.erase F)) , p-left-gap (I.nodes (Raw.erase D)) (I.nodes (Raw.erase F))))

product-body-smaller : (a b : Nat) {D F t : T.Code n} {body : T.Code (suc n)}
  → Raw.erase t ≡ I._·_ (I._·_ (I.atom (M.p a b)) (Raw.erase D)) (Raw.erase F)
  → I.Image (Raw.erase D) (Raw.erase F) (Raw.erase body)
  → H.weight body < H.weight t
product-body-smaller a b {D} {F} {t} {body} shape image = compare-weight body t
  (<-trans
    (subst (λ x → I.nodes x < I.nodes (Raw.erase F)) (I.open-exact image) (I.open-smaller image))
    (subst (λ x → I.nodes (Raw.erase F) < I.nodes x) (sym shape)
      ((2 + I.nodes (Raw.erase D)) , p-right-gap (I.nodes (Raw.erase D)) (I.nodes (Raw.erase F)))))

-- Neutral spines cannot be mistaken for a fixed abstraction/product image.
-- Six applications exceed every inspected abstraction prefix, so seven
-- structural cases suffice, independently of spine length and annotations.
neutral-function : {t : T.Code n} → Neutral t → H.function-view t ≡ nothing
neutral-function (free i) = refl
neutral-function (application (free i) x₁) = refl
neutral-function (application (application (free i) x₁) x₂) = refl
neutral-function (application (application (application (free i) x₁) x₂) x₃) = refl
neutral-function (application (application (application (application (free i) x₁) x₂) x₃) x₄) = refl
neutral-function (application (application (application (application (application (free i) x₁) x₂) x₃) x₄) x₅) = refl
neutral-function (application (application (application (application (application (application f x₁) x₂) x₃) x₄) x₅) x₆) = refl

neutral-product : {t : T.Code n} → Neutral t → H.product-view t ≡ nothing
neutral-product (free i) = refl
neutral-product (application (free i) x₁) = refl
neutral-product (application (application (free i) x₁) x₂) = refl
neutral-product (application (application (application f x₁) x₂) x₃) = refl

private
  left-gap : (f x : Nat) → x + suc f ≡ suc (f + x)
  left-gap f x = solveℕ!
  right-gap : (f x : Nat) → f + suc x ≡ suc (f + x)
  right-gap f x = solveℕ!

application-left-smaller : (a b : Nat) (D E f x : T.Code n)
  → H.weight f < H.weight (T.application a b D E f x)
application-left-smaller a b D E f x = H.weight x , left-gap (H.weight f) (H.weight x)

application-right-smaller : (a b : Nat) (D E f x : T.Code n)
  → H.weight x < H.weight (T.application a b D E f x)
application-right-smaller a b D E f x = H.weight f , right-gap (H.weight f) (H.weight x)
