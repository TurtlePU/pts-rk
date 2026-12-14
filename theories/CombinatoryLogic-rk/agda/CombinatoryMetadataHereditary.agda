{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryMetadataHereditary where

-- Concrete hereditary substitution repairing EVERY application annotation.
-- The neutral branch opens its literal family bracket, traverses that body
-- under the repaired domain, then reconstructs the annotation by the same
-- deterministic compiler. Structural fuel counts the full annotated tree.
-- Totality and preservation are proved in CombinatoryMetadataCorrectness.
open import PTSPrelude
open import Cubical.Data.Maybe using (just; nothing)
import Cubical.Data.Maybe as Maybe
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
import CombinatoryAnnotatedOpening as Opening
import CombinatoryPrefixReannotation as P
import CombinatoryHereditary as H
import CombinatoryFullMeasure as Measure
private module T = A.Syntax A.CatalogueAtom

plain : H.Operation → H.Operation → H.Operation
plain visit lower Γ σ (T.universe i) = just (T.universe i)
plain visit lower Γ σ (T.atom h) = nothing
plain visit lower Γ σ (T.var i) = just (σ i)
plain visit lower Γ σ (T.application a b D E f x) = P.choose (Opening.unbracket E)
  (λ family → P.choose (visit Γ σ D)
    (λ D′ → P.choose (visit (Atom.extend Γ a D′) (H.lift σ) family)
      (λ family′ → P.choose (visit Γ σ f)
        (λ f′ → P.choose (visit Γ σ x)
          (λ x′ → H.apply lower Γ a b D′ (C.compile-fixed Γ a D′ family′) f′ x′)))))

step : H.Operation → H.Operation → H.Operation
step visit lower Γ σ t = Maybe.rec
  (Maybe.rec (plain visit lower Γ σ t) (H.rebuild-product visit Γ σ) (H.product-view t))
  (H.rebuild-function visit Γ σ) (H.function-view t)

worker : H.Operation → Nat → H.Operation
worker lower zero Γ σ t = nothing
worker lower (suc fuel) Γ σ t = step (worker lower fuel) lower Γ σ t

hereditary : Nat → H.Operation
hereditary zero Γ σ t = worker (λ _ _ _ → nothing) (suc (Measure.size t)) Γ σ t
hereditary (suc r) Γ σ t = worker (hereditary r) (suc (Measure.size t)) Γ σ t
