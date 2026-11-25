{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryBoundedDelayedSoundness where

-- Genuine interpretation of EVERY rule in the actual finite243 family.
-- The conclusion holds for arbitrary first-order data and intermediates.
-- No raw/source soundness or scoped endpoint theorem is a model premise.
open import PTSPrelude
open import Cubical.Data.Unit using (tt)
import CombinatoryDataTree as D
import CombinatoryRawExpansionData as Raw
import CombinatoryRawDelayedData as L
import CombinatoryRawDelayedContexts as C
import CombinatoryBoundedContexts as B
import CombinatoryBoundedAlgebra as M
import CombinatoryIntrinsicEqualityRules as Base
import CombinatoryDelayedPointRules as Points
import CombinatoryDelayedRepresentationRules as Representation
import CombinatoryDelayedLawRules as Laws
import CombinatoryDelayedFormationRules as Formation
import ChurchRuleSyntax as Rule
import ChurchRuleSemantics as Model
import CombinatoryBoundedPointMethods as Point
import CombinatoryBoundedReflectionMethods as Reflection
import CombinatoryBoundedLawMethods as Law
open import CombinatoryBoundedDelayedSemantics

base-methods : Model.ProofMethods Semantic Formation.rules Base.schemas
base-methods = (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , tt

points-methods : Model.ProofMethods Semantic Formation.rules Points.schemas
points-methods = Model.append-proof {P = Semantic} {rules = Formation.rules} {rs = Base.schemas} {ss = Points.new-schemas} base-methods Point.methods

representation-methods : Model.ProofMethods Semantic Formation.rules Representation.schemas
representation-methods = Model.append-proof {P = Semantic} {rules = Formation.rules} {rs = Points.schemas} {ss = Representation.new-schemas} points-methods Reflection.representation-methods

laws-methods : Model.ProofMethods Semantic Formation.rules Laws.schemas
laws-methods = Model.append-proof {P = Semantic} {rules = Formation.rules} {rs = Representation.schemas} {ss = Laws.new-schemas} representation-methods Law.methods

formation-methods : Model.ProofMethods Semantic Formation.rules Formation.schemas
formation-methods = Model.append-proof {P = Semantic} {rules = Formation.rules} {rs = Laws.schemas} {ss = Formation.new-schemas} laws-methods Reflection.formation-methods

model : Model.ProofModel Semantic Formation.rules
model = Model.from-proof-methods {P = Semantic} {rs = Formation.schemas} formation-methods

sound : ∀ {J} → Rule.Derivation Formation.rules J → Semantic J
sound = Model.interpret-proof model

good : ∀ {g} → Rule.Derivation Formation.rules (D.tag 40 (D.field1 g)) → B.Good (C.context g)
good = sound
form : ∀ {g r a} → Rule.Derivation Formation.rules (D.tag 41 (D.field3 g r a))
  → M.Form (C.context g) (Raw.number r) (L.type a)
form = sound
has : ∀ {g t r a} → Rule.Derivation Formation.rules (D.tag 42 (D.field4 g t r a))
  → M.Has (C.context g) (L.term t) (Raw.number r) (L.type a)
has = sound
sub : ∀ {g d ss} → Rule.Derivation Formation.rules (D.tag 43 (D.field3 g d ss))
  → M.Sub (C.context g) (C.context d) (L.images ss)
sub = sound
context-equality : ∀ {g d} → Rule.Derivation Formation.rules (D.tag 44 (D.field2 g d)) → B.ContextEq (C.context g) (C.context d)
context-equality = sound
type-equality : ∀ {g a t b u} → Rule.Derivation Formation.rules (D.tag 45 (D.field3 g (D.field2 a t) (D.field2 b u)))
  → M.TypeEq (C.context g) (Raw.number a) (L.type t) (Raw.number b) (L.type u)
type-equality = sound
term-equality : ∀ {g t a T u b U} → Rule.Derivation Formation.rules (D.tag 46 (D.field3 g (D.field3 t a T) (D.field3 u b U)))
  → M.TermEq (C.context g) (L.term t) (Raw.number a) (L.type T) (L.term u) (Raw.number b) (L.type U)
term-equality = sound
sub-equality : ∀ {g d ss ts} → Rule.Derivation Formation.rules (D.tag 47 (D.field4 g d ss ts))
  → M.SubEq (C.context g) (C.context d) (L.images ss) (L.images ts)
sub-equality = sound
