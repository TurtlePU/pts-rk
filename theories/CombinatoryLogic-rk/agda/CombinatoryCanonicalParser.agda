{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCanonicalParser where

-- Deterministic proof-side readback of already canonical binder-free data.
-- This parses fixed abstraction/product spines; it never reduces a native
-- term. Certificates do not participate in computation.
open import PTSPrelude
open import Cubical.Data.Maybe using (Maybe; just; nothing)
import Cubical.Data.Maybe as Maybe
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
import CombinatoryCanonicalInputs as N
import CombinatoryCanonicalReadback as Read
import CombinatoryHereditary as H
import CombinatoryHereditaryViews as V
import CombinatoryFullMeasure as Measure
import BoundedReduction as Raw
import NativeTyping as Native
import Cubical.Data.Empty
import DependentStrongImages as Strong
open import Cubical.Data.Nat.Order using (_<_; ≤-trans; pred-≤-pred; ¬-<-zero; ≤-refl)
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

Operation : Set
Operation = ∀ {n} → T.Code n → Maybe (Native.Term n)

join : ∀ {a b c} {X : Set a} {Y : Set b} {Z : Set c}
  → (X → Y → Z) → Maybe X → Maybe Y → Maybe Z
join f nothing y = nothing
join f (just x) nothing = nothing
join f (just x) (just y) = just (f x y)

plain : Operation → Operation
plain visit (T.universe i) = just (Raw.U i)
plain visit (T.atom h) = nothing
plain visit (T.var i) = just (Raw.var i)
plain visit (T.application a b D E f x) = join Raw.app (visit f) (visit x)

function : Operation → H.Function n → Maybe (Native.Term n)
function visit (H.function a D body) = join Raw.lam (visit D) (visit body)

product : Operation → H.Product n → Maybe (Native.Term n)
product visit (H.product a b D body) = join Raw.pi (visit D) (visit body)

step : Operation → Operation
step visit t = Maybe.rec
  (Maybe.rec (plain visit t) (product visit) (H.product-view t))
  (function visit) (H.function-view t)

worker : Nat → Operation
worker zero t = nothing
worker (suc fuel) t = step (worker fuel) t

parse : Operation
parse t = worker (suc (Measure.size t)) t

private
  function-step : (visit : Operation) (Γ : C.Context n) (a : Nat)
    (D : T.Code n) (body : T.Code (suc n))
    → step visit (C.compile-fixed Γ a D body) ≡ join Raw.lam (visit D) (visit body)
  function-step visit Γ a D body = cong
    (Maybe.rec (Maybe.rec (plain visit t) (product visit) (H.product-view t)) (function visit))
    (V.function-compile A.classifier-program Γ a D body)
    where t = C.compile-fixed Γ a D body

  product-step : (visit : Operation) (Γ : C.Context n) (a b : Nat)
    (D : T.Code n) (body : T.Code (suc n))
    → step visit (Atom.product Γ a b D body) ≡ join Raw.pi (visit D) (visit body)
  product-step visit Γ a b D body = cong
    (Maybe.rec (Maybe.rec (plain visit t) (product visit) (H.product-view t)) (function visit))
    (V.function-product Γ a b D body)
    ∙ cong (Maybe.rec (plain visit t) (product visit)) (V.product-product Γ a b D body)
    where t = Atom.product Γ a b D body

  neutral-step : (visit : Operation) {t : T.Code n} → N.Neutral t
    → step visit t ≡ plain visit t
  neutral-step visit {t} p = cong
    (Maybe.rec (Maybe.rec (plain visit t) (product visit) (H.product-view t)) (function visit))
    (N.neutral-function p)
    ∙ cong (Maybe.rec (plain visit t) (product visit)) (N.neutral-product p)

  below : ∀ {i j fuel} → i < j → j < suc fuel → i < fuel
  below p q = ≤-trans p (pred-≤-pred q)

mutual
  worker-correct : (fuel : Nat) {t : T.Code n} (p : N.Normal t)
    → Measure.size t < fuel → worker fuel t ≡ just (Read.read p)
  worker-correct zero p less = Cubical.Data.Empty.rec (¬-<-zero less)
  worker-correct (suc fuel) (N.universe i) less = refl
  worker-correct (suc fuel) (N.neutral p) less = neutral-correct (suc fuel) p less
  worker-correct (suc fuel) (N.function Γ a D body nD nb) less = function-step (worker fuel) Γ a D body
    ∙ cong₂ (join Raw.lam)
      (worker-correct fuel nD (below (Measure.compile-domain-smaller A.classifier-program Γ a D body) less))
      (worker-correct fuel nb (below (Measure.compile-body-smaller A.classifier-program Γ a D body) less))
  worker-correct (suc fuel) (N.product Γ a b D body nD nb) less = product-step (worker fuel) Γ a b D body
    ∙ cong₂ (join Raw.pi)
      (worker-correct fuel nD (below (Measure.product-domain-smaller Γ a b D body) less))
      (worker-correct fuel nb (below (Measure.product-body-smaller Γ a b D body) less))

  neutral-correct : (fuel : Nat) {t : T.Code n} (p : N.Neutral t)
    → Measure.size t < fuel → worker fuel t ≡ just (Strong.read-neutral (N.neutral-strong p))
  neutral-correct zero p less = Cubical.Data.Empty.rec (¬-<-zero less)
  neutral-correct (suc fuel) (N.free i) less = refl
  neutral-correct (suc fuel) {t = T.application a b D E f x} p@(N.application nf nx) less =
    neutral-step (worker fuel) p ∙ cong₂ (join Raw.app)
      (neutral-correct fuel nf (below (Measure.application-function-smaller a b D E f x) less))
      (worker-correct fuel nx (below (Measure.application-argument-smaller a b D E f x) less))

correct : {t : T.Code n} (p : N.Normal t) → parse t ≡ just (Read.read p)
correct {t = t} p = worker-correct (suc (Measure.size t)) p ≤-refl
