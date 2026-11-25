{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRawAnnotatedSoundness where

-- Reverse annotation expansion, proved for arbitrary full243 derivations.
-- The fixed-head premise is interpreted by the independently checked head
-- projection; recursive annotation premises use actual induction hypotheses.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
open import Cubical.Data.Unit using (Unit; tt)
import CombinatoryDataTree as D
import CombinatoryExpansionRules as Expansion
import CombinatoryIntrinsicRules as Intrinsic
import CombinatoryIntrinsicEqualityRules as Equality
import CombinatoryDelayedPointRules as Points
import CombinatoryDelayedRepresentationRules as Representation
import CombinatoryDelayedLawRules as Laws
import CombinatoryDelayedFormationRules as Formation
import ChurchRuleSyntax as Rule
import ChurchRuleExtension as Extension
import ChurchRuleSemantics as Model
import CombinatoryRawHeadSoundness as Head
import CombinatoryRawAnnotatedData as A
open import CombinatoryRawExpansionData
open import CombinatoryImageRules using (lookup)
open import CombinatoryRawExpansionSemantics using (n25)
pattern n26 = suc n25
pattern n27 = suc n26
pattern n28 = suc n27

meaning : Nat → D.Tree → Set
meaning n26 (D.node t (D.node T D.leaf)) = A.annotated t ≡ decode T
meaning n27 (D.node g (D.node d D.leaf)) = A.context g ≡ A.raw-list d
meaning n28 (D.node e (D.node ts D.leaf)) = A.images e ≡ A.raw-list ts
meaning _ _ = Unit
Semantic : D.Tree → Set
Semantic D.leaf = Unit
Semantic (D.node tag fields) = meaning (number tag) fields

method0 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas fzero)
method0 σ ds ps = refl

method1 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc fzero))
method1 σ ds ps = Head.head (ds fzero)

method2 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc fzero)))
method2 σ ds ps = refl

method3 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc fzero))))
method3 σ ds ps = cong₂ application (ps fzero) (ps (fsuc fzero))

method4 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc fzero)))))
method4 σ ds ps = refl

method5 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
method5 σ ds ps = cong₂ A.cons (ps (fsuc fzero)) (ps fzero)

method6 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
method6 σ ds ps = refl

method7 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
method7 σ ds ps = cong₂ A.cons (ps fzero) (ps (fsuc fzero))

method8 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))
method8 σ ds ps = tt

method9 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))
method9 σ ds ps = tt

method10 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))
method10 σ ds ps = tt

method11 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))
method11 σ ds ps = tt

method12 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))
method12 σ ds ps = tt

method13 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))
method13 σ ds ps = tt

method14 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))
method14 σ ds ps = tt

method15 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))
method15 σ ds ps = tt

method16 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))
method16 σ ds ps = tt

method17 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))
method17 σ ds ps = tt

method18 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))
method18 σ ds ps = tt

expansion-methods : Model.ProofMethods Semantic Formation.rules Expansion.schemas
expansion-methods = (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , tt

intrinsic-new : Model.ProofMethods Semantic Formation.rules Intrinsic.new-schemas
intrinsic-new = method0 , method1 , method2 , method3 , method4 , method5 , method6 , method7 , method8 , method9 , method10 , method11 , method12 , method13 , method14 , method15 , method16 , method17 , method18 , tt

intrinsic-methods : Model.ProofMethods Semantic Formation.rules Intrinsic.schemas
intrinsic-methods = Model.append-proof {P = Semantic} {rules = Formation.rules} {rs = Expansion.schemas} {ss = Intrinsic.new-schemas} expansion-methods intrinsic-new

equality-new : Model.ProofMethods Semantic Formation.rules Equality.new-schemas
equality-new = (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , tt

equality-methods : Model.ProofMethods Semantic Formation.rules Equality.schemas
equality-methods = Model.append-proof {P = Semantic} {rules = Formation.rules} {rs = Intrinsic.schemas} {ss = Equality.new-schemas} intrinsic-methods equality-new

points-new : Model.ProofMethods Semantic Formation.rules Points.new-schemas
points-new = (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , tt

points-methods : Model.ProofMethods Semantic Formation.rules Points.schemas
points-methods = Model.append-proof {P = Semantic} {rules = Formation.rules} {rs = Equality.schemas} {ss = Points.new-schemas} equality-methods points-new

representation-new : Model.ProofMethods Semantic Formation.rules Representation.new-schemas
representation-new = (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , tt

representation-methods : Model.ProofMethods Semantic Formation.rules Representation.schemas
representation-methods = Model.append-proof {P = Semantic} {rules = Formation.rules} {rs = Points.schemas} {ss = Representation.new-schemas} points-methods representation-new

laws-new : Model.ProofMethods Semantic Formation.rules Laws.new-schemas
laws-new = (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , tt

laws-methods : Model.ProofMethods Semantic Formation.rules Laws.schemas
laws-methods = Model.append-proof {P = Semantic} {rules = Formation.rules} {rs = Representation.schemas} {ss = Laws.new-schemas} representation-methods laws-new

formation-new : Model.ProofMethods Semantic Formation.rules Formation.new-schemas
formation-new = (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , tt

formation-methods : Model.ProofMethods Semantic Formation.rules Formation.schemas
formation-methods = Model.append-proof {P = Semantic} {rules = Formation.rules} {rs = Laws.schemas} {ss = Formation.new-schemas} laws-methods formation-new

model : Model.ProofModel Semantic Formation.rules
model = Model.from-proof-methods {P = Semantic} {rs = Formation.schemas} formation-methods

lift-intrinsic : ∀ {J} → Rule.Derivation Intrinsic.rules J → Rule.Derivation Formation.rules J
lift-intrinsic p = Extension.extend Laws.schemas Formation.new-schemas
  (Extension.extend Representation.schemas Laws.new-schemas
    (Extension.extend Points.schemas Representation.new-schemas
      (Extension.extend Equality.schemas Points.new-schemas
        (Extension.extend Intrinsic.schemas Equality.new-schemas p))))

expanded : ∀ {t T} → Rule.Derivation Formation.rules (D.tag 26 (D.field2 t T)) → A.annotated t ≡ decode T
expanded p = Model.interpret-proof model p
context : ∀ {g d} → Rule.Derivation Formation.rules (D.tag 27 (D.field2 g d)) → A.context g ≡ A.raw-list d
context p = Model.interpret-proof model p
images : ∀ {e ts} → Rule.Derivation Formation.rules (D.tag 28 (D.field2 e ts)) → A.images e ≡ A.raw-list ts
images p = Model.interpret-proof model p
