{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryBoundedDelayedSemantics where

-- The semantic family for the delayed four-sort quotient. Formation carries
-- independently constructed typing, while equations carry both formed
-- endpoints and actual equality certificates. Rule closure is proved in the
-- separate finite-method modules; it is not a parameter of this definition.
open import PTSPrelude
open import Cubical.Data.Unit using (Unit; tt)
import CombinatoryDataTree as D
import CombinatoryRawExpansionData as Raw
import CombinatoryRawAnnotatedData as A
import CombinatoryRawDelayedData as L
import CombinatoryRawDelayedContexts as C
import CombinatoryBoundedContexts as B
import CombinatoryBoundedAlgebra as M
open Raw using (f1; f2)
open import CombinatoryRawHeadData using (f3; f4)
open import CombinatoryBoundedIntrinsicSoundness using (n39)
pattern n40 = suc n39
pattern n41 = suc n40
pattern n42 = suc n41
pattern n43 = suc n42
pattern n44 = suc n43
pattern n45 = suc n44
pattern n46 = suc n45
pattern n47 = suc n46

meaning : Nat → D.Tree → Set
meaning n40 (f1 g) = B.Good (C.context g)
meaning n41 (f3 g r a) = M.Form (C.context g) (Raw.number r) (L.type a)
meaning n42 (f4 g t r a) = M.Has (C.context g) (L.term t) (Raw.number r) (L.type a)
meaning n43 (f3 g d ss) = M.Sub (C.context g) (C.context d) (L.images ss)
meaning n44 (f2 g d) = B.ContextEq (C.context g) (C.context d)
meaning n45 (f3 g (f2 a t) (f2 b u)) = M.TypeEq (C.context g) (Raw.number a) (L.type t) (Raw.number b) (L.type u)
meaning n46 (f3 g (f3 t a A) (f3 u b C₀)) = M.TermEq (C.context g) (L.term t) (Raw.number a) (L.type A) (L.term u) (Raw.number b) (L.type C₀)
meaning n47 (f4 g d ss ts) = M.SubEq (C.context g) (C.context d) (L.images ss) (L.images ts)
meaning _ _ = Unit
Semantic : D.Tree → Set
Semantic D.leaf = Unit
Semantic (D.node h fields) = meaning (Raw.number h) fields

identity-path : (g : D.Tree) → L.identity (L.context g) ≡ M.id (C.context g)
identity-path g = cong L.identity (sym (C.entries g))
weakening-path : (g : D.Tree) → L.map (Raw.rename suc) (L.identity (L.context g)) ≡ M.weak (C.context g)
weakening-path g = cong (L.map (Raw.rename suc)) (identity-path g)
singleton-path : (g : D.Tree) (x : Raw.Term) → A.cons x (L.identity (L.context g)) ≡ M.singleton (C.context g) x
singleton-path g x = cong (A.cons x) (identity-path g)

import CombinatoryBoundedDataLaws as Data
lift-path : (g : D.Tree) (σ : A.Terms)
  → A.cons (Raw.free zero) (M.compose (L.map (Raw.rename suc) (L.identity (L.context g))) σ)
    ≡ Data.lift-images (C.context g) σ
lift-path g σ = cong (λ xs → A.cons (Raw.free zero) (M.compose xs σ)) (weakening-path g)
