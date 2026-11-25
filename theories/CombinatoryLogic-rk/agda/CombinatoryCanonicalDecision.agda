{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCanonicalDecision where

-- A deterministic validator reconstructs the canonical metadata grammar from
-- literal code. It compares annotations, opens finite images and recursively
-- checks their smaller components; no native normalization is performed.
open import PTSPrelude
open import Cubical.Data.Maybe using (Maybe; just; nothing)
import Cubical.Data.Maybe as Maybe
open import Cubical.Relation.Nullary using (Dec; yes; no)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
import CombinatoryCanonicalMetadata as Canon
import CombinatoryCodeComparison as Eq
open import CombinatoryStrictComparison using (_≡ᵇ_; reflᵇ)
import CombinatoryFullMeasure as Measure
import CombinatoryHereditary as H
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

private
  map : {X Y : Set} → (X → Y) → Maybe X → Maybe Y
  map f nothing = nothing
  map f (just x) = just (f x)

  bind : {X Y : Set} → Maybe X → (X → Maybe Y) → Maybe Y
  bind nothing f = nothing
  bind (just x) f = f x

NormalOperation NeutralOperation : Set
NormalOperation = ∀ {n} (Δ : C.Context n) (t : T.Code n) → Maybe (Canon.Canonical Δ t)
NeutralOperation = ∀ {n} (Δ : C.Context n) (t : T.Code n) → Maybe (Canon.Neutral Δ t)

private
  cast : {X : Set} (P : X → Set) {x y : X} → Maybe (x ≡ᵇ y) → Maybe (P y) → Maybe (P x)
  cast P nothing value = nothing
  cast P (just reflᵇ) value = value

function : NormalOperation → (Δ : C.Context n) (t : T.Code n) → H.Function n → Maybe (Canon.Canonical Δ t)
function visit Δ t (H.function a D body) = cast (Canon.Canonical Δ)
  (Eq.compare t (C.compile-fixed Δ a D body))
  (bind (visit Δ D) (λ nD → bind (visit (Atom.extend Δ a D) body)
    (λ nb → just (Canon.function a D body nD nb))))

product : NormalOperation → (Δ : C.Context n) (t : T.Code n) → H.Product n → Maybe (Canon.Canonical Δ t)
product visit Δ t (H.product a b D body) = cast (Canon.Canonical Δ)
  (Eq.compare t (Atom.product Δ a b D body))
  (bind (visit Δ D) (λ nD → bind (visit (Atom.extend Δ a D) body)
    (λ nb → just (Canon.product a b D body nD nb))))

family : NormalOperation → NeutralOperation → (Δ : C.Context n)
  (a b : Nat) (D E f x : T.Code n) → H.Function n
  → Maybe (Canon.Neutral Δ (T.application a b D E f x))
family visit spine Δ a b D E f x (H.function _ _ body) = cast (Canon.Neutral Δ)
  (Eq.compare (T.application a b D E f x)
    (T.application a b D (C.compile-fixed Δ a D body) f x))
  (bind (visit Δ D) (λ nD → bind (visit (Atom.extend Δ a D) body)
    (λ nb → bind (spine Δ f) (λ nf → bind (visit Δ x)
      (λ nx → just (Canon.application a b D body nD nb nf nx))))))

neutral-step : NormalOperation → NeutralOperation → NeutralOperation
neutral-step visit spine Δ (T.universe i) = nothing
neutral-step visit spine Δ (T.atom h) = nothing
neutral-step visit spine Δ (T.var i) = just (Canon.free i)
neutral-step visit spine Δ (T.application a b D E f x) = Maybe.rec nothing
  (family visit spine Δ a b D E f x) (H.function-view E)

plain : NormalOperation → NeutralOperation → NormalOperation
plain visit spine Δ (T.universe i) = just (Canon.universe i)
plain visit spine Δ (T.atom h) = nothing
plain visit spine Δ (T.var i) = just (Canon.neutral (Canon.free i))
plain visit spine Δ t@(T.application a b D E f x) = map Canon.neutral (neutral-step visit spine Δ t)

step : NormalOperation → NeutralOperation → NormalOperation
step visit spine Δ t = Maybe.rec
  (Maybe.rec (plain visit spine Δ t) (product visit Δ t) (H.product-view t))
  (function visit Δ t) (H.function-view t)

mutual
  normal : Nat → NormalOperation
  normal zero Δ t = nothing
  normal (suc fuel) Δ t = step (normal fuel) (neutral fuel) Δ t

  neutral : Nat → NeutralOperation
  neutral zero Δ t = nothing
  neutral (suc fuel) Δ t = neutral-step (normal fuel) (neutral fuel) Δ t

check : NormalOperation
check Δ t = normal (suc (Measure.size t)) Δ t

import Cubical.Data.Empty as Empty
import CombinatoryCanonicalInputs as N
import CombinatoryHereditaryViews as Views
open import Cubical.Data.Nat.Order using (_<_; ≤-trans; pred-≤-pred; ¬-<-zero; ≤-refl)

Succeeds : {X : Set} → Maybe X → Set
Succeeds value = Σ _ (λ x → value ≡ just x)

private
  bind-success : {X Y : Set} {value : Maybe X} {f : X → Maybe Y}
    → Succeeds value → (∀ x → Succeeds (f x)) → Succeeds (bind value f)
  bind-success {f = f} (x , e) k with k x
  ... | y , ey = y , cong (λ value → bind value f) e ∙ ey

  map-success : {X Y : Set} (f : X → Y) {value : Maybe X}
    → Succeeds value → Succeeds (map f value)
  map-success f (x , e) = f x , cong (map f) e

  cast-success : {X : Set} (P : X → Set) {x : X}
    (comparison : Maybe (x ≡ᵇ x)) {value : Maybe (P x)}
    → comparison ≡ just reflᵇ → Succeeds value → Succeeds (cast P comparison value)
  cast-success P comparison {value} self (p , e) = p ,
    cong (λ chosen → cast P chosen value) self ∙ e

  along : {X : Set} {left right : Maybe X} → left ≡ right → Succeeds right → Succeeds left
  along e (x , p) = x , e ∙ p

  below : ∀ {i j fuel} → i < j → j < suc fuel → i < fuel
  below p q = ≤-trans p (pred-≤-pred q)

  function-step : (visit : NormalOperation) (spine : NeutralOperation) (Δ : C.Context n)
    (a : Nat) (D : T.Code n) (body : T.Code (suc n))
    → step visit spine Δ (C.compile-fixed Δ a D body)
      ≡ function visit Δ (C.compile-fixed Δ a D body) (H.function a D body)
  function-step visit spine Δ a D body = cong
    (Maybe.rec (Maybe.rec (plain visit spine Δ t) (product visit Δ t) (H.product-view t)) (function visit Δ t))
    (Views.function-compile A.classifier-program Δ a D body)
    where t = C.compile-fixed Δ a D body

  product-step : (visit : NormalOperation) (spine : NeutralOperation) (Δ : C.Context n)
    (a b : Nat) (D : T.Code n) (body : T.Code (suc n))
    → step visit spine Δ (Atom.product Δ a b D body)
      ≡ product visit Δ (Atom.product Δ a b D body) (H.product a b D body)
  product-step visit spine Δ a b D body = cong
    (Maybe.rec (Maybe.rec (plain visit spine Δ t) (product visit Δ t) (H.product-view t)) (function visit Δ t))
    (Views.function-product Δ a b D body)
    ∙ cong (Maybe.rec (plain visit spine Δ t) (product visit Δ t)) (Views.product-product Δ a b D body)
    where t = Atom.product Δ a b D body

  neutral-view : (visit : NormalOperation) (spine : NeutralOperation) {Δ : C.Context n} {t : T.Code n}
    → Canon.Neutral Δ t → step visit spine Δ t ≡ plain visit spine Δ t
  neutral-view visit spine {Δ} {t} p = cong
    (Maybe.rec (Maybe.rec (plain visit spine Δ t) (product visit Δ t) (H.product-view t)) (function visit Δ t))
    (N.neutral-function (Canon.neutral-normal p))
    ∙ cong (Maybe.rec (plain visit spine Δ t) (product visit Δ t)) (N.neutral-product (Canon.neutral-normal p))

  plain-neutral : (visit : NormalOperation) (spine : NeutralOperation) {Δ : C.Context n} {t : T.Code n}
    → Canon.Neutral Δ t → plain visit spine Δ t ≡ map Canon.neutral (neutral-step visit spine Δ t)
  plain-neutral visit spine (Canon.free i) = refl
  plain-neutral visit spine (Canon.application a b D body nD nb nf nx) = refl

mutual
  normal-complete : (fuel : Nat) {Δ : C.Context n} {t : T.Code n}
    → Canon.Canonical Δ t → Measure.size t < fuel → Succeeds (normal fuel Δ t)
  normal-complete zero p size = Empty.rec (¬-<-zero size)
  normal-complete (suc fuel) (Canon.universe i) size = Canon.universe i , refl
  normal-complete (suc fuel) (Canon.neutral p) size = along
    (neutral-view (normal fuel) (neutral fuel) p ∙ plain-neutral (normal fuel) (neutral fuel) p)
    (map-success Canon.neutral (neutral-complete (suc fuel) p size))
  normal-complete (suc fuel) {Δ} (Canon.function a D body nD nb) size =
    along (function-step (normal fuel) (neutral fuel) Δ a D body)
      (cast-success (Canon.Canonical Δ) (Eq.compare t t) (Eq.self t)
        (bind-success (normal-complete fuel nD
          (below (Measure.compile-domain-smaller A.classifier-program Δ a D body) size))
          (λ pD → bind-success (normal-complete fuel nb
            (below (Measure.compile-body-smaller A.classifier-program Δ a D body) size))
            (λ pb → Canon.function a D body pD pb , refl))))
    where t = C.compile-fixed Δ a D body
  normal-complete (suc fuel) {Δ} (Canon.product a b D body nD nb) size =
    along (product-step (normal fuel) (neutral fuel) Δ a b D body)
      (cast-success (Canon.Canonical Δ) (Eq.compare t t) (Eq.self t)
        (bind-success (normal-complete fuel nD
          (below (Measure.product-domain-smaller Δ a b D body) size))
          (λ pD → bind-success (normal-complete fuel nb
            (below (Measure.product-body-smaller Δ a b D body) size))
            (λ pb → Canon.product a b D body pD pb , refl))))
    where t = Atom.product Δ a b D body

  neutral-complete : (fuel : Nat) {Δ : C.Context n} {t : T.Code n}
    → Canon.Neutral Δ t → Measure.size t < fuel → Succeeds (neutral fuel Δ t)
  neutral-complete zero p size = Empty.rec (¬-<-zero size)
  neutral-complete (suc fuel) (Canon.free i) size = Canon.free i , refl
  neutral-complete (suc fuel) {Δ} {t = T.application a b D E f x}
    (Canon.application .a .b .D body nD nb nf nx) size =
    along (cong (Maybe.rec nothing (family (normal fuel) (neutral fuel) Δ a b D E f x))
      (Views.function-compile A.classifier-program Δ a D body))
      (cast-success (Canon.Neutral Δ) (Eq.compare t t) (Eq.self t)
        (bind-success (normal-complete fuel nD (below (Measure.application-domain-smaller a b D E f x) size))
          (λ pD → bind-success (normal-complete fuel nb (below (Canon.family-body-smaller Δ a b D body f x) size))
            (λ pb → bind-success (neutral-complete fuel nf (below (Measure.application-function-smaller a b D E f x) size))
              (λ pf → bind-success (normal-complete fuel nx (below (Measure.application-argument-smaller a b D E f x) size))
                (λ px → Canon.application a b D body pD pb pf px , refl))))))
    where t = T.application a b D E f x

complete : {Δ : C.Context n} {t : T.Code n} → Canon.Canonical Δ t → Succeeds (check Δ t)
complete {t = t} p = normal-complete (suc (Measure.size t)) p ≤-refl
