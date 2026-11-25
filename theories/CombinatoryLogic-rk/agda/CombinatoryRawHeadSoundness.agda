{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRawHeadSoundness where

-- Reverse fixed-head interpretation in the full243 family. Arbitrary raw
-- labels and stage fields are permitted; actual rule premises establish the
-- chosen telescope and expansion. The one literal catalogue is reused.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
open import Cubical.Data.Unit using (Unit; tt)
import CombinatoryDataTree as D
import ChurchRuleSyntax as Rule
import ChurchRuleSemantics as Model
import CombinatoryEqualityRules as Earlier
import CombinatoryHeadRules as Heads
import CombinatoryExpansionRules as Expansion
import CombinatoryIntrinsicRules as Intrinsic
import CombinatoryIntrinsicEqualityRules as Equality
import CombinatoryDelayedPointRules as Points
import CombinatoryDelayedRepresentationRules as Representation
import CombinatoryDelayedLawRules as Laws
import CombinatoryDelayedFormationRules as Formation
open import CombinatoryImageRules using (lookup)
open import CombinatoryRawExpansionData
import CombinatoryRawHeadData as H
open import CombinatoryRawExpansionSemantics using (n7; n10; n11; n12; n13; n14; n15)

meaning : Nat → D.Tree → Set
meaning n7 (D.node h (D.node t D.leaf)) = H.head h ≡ decode t
meaning n10 (D.node a (D.node b (D.node r D.leaf))) = max (number a) (number b) ≡ number r
meaning n11 (D.node h (D.node ts D.leaf)) = H.fixed h ≡ H.decode-telescope ts
meaning n12 (D.node ts (D.node t D.leaf)) = H.term (H.decode-telescope ts) ≡ decode t
meaning n13 (D.node ts (D.node k (D.node d (D.node us D.leaf)))) = H.cut (H.decode-telescope ts) (number k) (number d) ≡ H.decode-telescope us
meaning n14 (D.node ts (D.node j (D.node us D.leaf))) = H.domain (H.decode-telescope ts) (number j) ≡ H.decode-telescope us
meaning n15 (D.node ts (D.node e (D.node t D.leaf))) = H.exposed (H.decode-telescope ts) (number e) ≡ decode t
meaning _ _ = Unit
Semantic : D.Tree → Set
Semantic D.leaf = Unit
Semantic (D.node tag fields) = meaning (number tag) fields

method0 : Model.Action Semantic (lookup Heads.new-schemas fzero)
method0 σ ps = refl

method1 : Model.Action Semantic (lookup Heads.new-schemas (fsuc fzero))
method1 σ ps = refl

method2 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc fzero)))
method2 σ ps = cong suc (ps fzero)

method3 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc fzero))))
method3 σ ps = refl

method4 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc (fsuc fzero)))))
method4 σ ps = cong (λ q → H.bind (universe (number (σ fzero))) (H.bind (product (free zero) (universe (number (σ (fsuc fzero))))) (H.end (universe q)))) (ps fzero)

method5 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
method5 σ ps = refl

method6 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
method6 σ ps = refl

method7 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
method7 σ ps = refl

method8 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))
method8 σ ps = refl

method9 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))
method9 σ ps = refl

method10 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))
method10 σ ps = refl

method11 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))
method11 σ ps = cong (product (decode (σ fzero))) (ps fzero)

method12 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))
method12 σ ps = refl

method13 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))
method13 σ ps = cong (H.bind (decode (σ fzero))) (ps fzero)

method14 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))
method14 σ ps = refl

method15 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))
method15 σ ps = cong (H.bind (decode (σ fzero))) (ps fzero)

method16 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))
method16 σ ps = (ps fzero)

method17 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))
method17 σ ps = cong (function (decode (σ fzero))) (ps fzero)

method18 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))
method18 σ ps = refl

method19 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))
method19 σ ps = refl

method20 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))
method20 σ ps = refl

method21 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))
method21 σ ps = refl

method22 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))
method22 σ ps = refl

method23 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))
method23 σ ps = refl

method24 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))
method24 σ ps = refl

method25 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))
method25 σ ps = cong H.term (ps fzero) ∙ (ps (fsuc fzero))

method26 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))
method26 σ ps = cong (λ ts → H.exposed ts (number (σ (fsuc fzero)))) (ps fzero) ∙ (ps (fsuc fzero))

method27 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))
method27 σ ps = cong (λ ts → H.exposed (H.cut ts (number (σ (fsuc fzero))) (number (σ (fsuc (fsuc (fsuc fzero)))))) (number (σ (fsuc (fsuc fzero))))) (ps fzero) ∙ cong (λ ts → H.exposed ts (number (σ (fsuc (fsuc fzero))))) (ps (fsuc fzero)) ∙ (ps (fsuc (fsuc fzero)))

method28 : Model.Action Semantic (lookup Heads.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))
method28 σ ps = cong (λ ts → H.exposed (H.domain ts (number (σ (fsuc fzero)))) (number (σ (fsuc (fsuc fzero))))) (ps fzero) ∙ cong (λ ts → H.exposed ts (number (σ (fsuc (fsuc fzero))))) (ps (fsuc fzero)) ∙ (ps (fsuc (fsuc fzero)))

earlier-methods : Model.Methods Semantic Earlier.schemas
earlier-methods = (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , tt

head-new : Model.Methods Semantic Heads.new-schemas
head-new = method0 , method1 , method2 , method3 , method4 , method5 , method6 , method7 , method8 , method9 , method10 , method11 , method12 , method13 , method14 , method15 , method16 , method17 , method18 , method19 , method20 , method21 , method22 , method23 , method24 , method25 , method26 , method27 , method28 , tt

head-methods : Model.Methods Semantic Heads.schemas
head-methods = Model.append {P = Semantic} {rs = Earlier.schemas} {ss = Heads.new-schemas} earlier-methods head-new

expansion-new : Model.Methods Semantic Expansion.new-schemas
expansion-new = (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , tt

expansion-methods : Model.Methods Semantic Expansion.schemas
expansion-methods = Model.append {P = Semantic} {rs = Heads.schemas} {ss = Expansion.new-schemas} head-methods expansion-new

intrinsic-new : Model.Methods Semantic Intrinsic.new-schemas
intrinsic-new = (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , tt

intrinsic-methods : Model.Methods Semantic Intrinsic.schemas
intrinsic-methods = Model.append {P = Semantic} {rs = Expansion.schemas} {ss = Intrinsic.new-schemas} expansion-methods intrinsic-new

equality-new : Model.Methods Semantic Equality.new-schemas
equality-new = (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , tt

equality-methods : Model.Methods Semantic Equality.schemas
equality-methods = Model.append {P = Semantic} {rs = Intrinsic.schemas} {ss = Equality.new-schemas} intrinsic-methods equality-new

points-new : Model.Methods Semantic Points.new-schemas
points-new = (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , tt

points-methods : Model.Methods Semantic Points.schemas
points-methods = Model.append {P = Semantic} {rs = Equality.schemas} {ss = Points.new-schemas} equality-methods points-new

representation-new : Model.Methods Semantic Representation.new-schemas
representation-new = (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , tt

representation-methods : Model.Methods Semantic Representation.schemas
representation-methods = Model.append {P = Semantic} {rs = Points.schemas} {ss = Representation.new-schemas} points-methods representation-new

laws-new : Model.Methods Semantic Laws.new-schemas
laws-new = (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , tt

laws-methods : Model.Methods Semantic Laws.schemas
laws-methods = Model.append {P = Semantic} {rs = Representation.schemas} {ss = Laws.new-schemas} representation-methods laws-new

formation-new : Model.Methods Semantic Formation.new-schemas
formation-new = (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , tt

formation-methods : Model.Methods Semantic Formation.schemas
formation-methods = Model.append {P = Semantic} {rs = Laws.schemas} {ss = Formation.new-schemas} laws-methods formation-new

model : Model.Model Semantic Formation.rules
model = Model.from-methods {P = Semantic} {rs = Formation.schemas} formation-methods

head : ∀ {h t} → Rule.Derivation Formation.rules (Earlier.head-judgment h t) → H.head h ≡ decode t
head p = Model.interpret model p
