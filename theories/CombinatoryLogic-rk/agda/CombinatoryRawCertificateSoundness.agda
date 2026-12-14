{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRawCertificateSoundness where

-- Reverse soundness of the actual109 raw expansion prefix even when a proof
-- belongs to the WHOLE243-rule family. Later conclusions have disjoint tags;
-- this projection is proved closed, not assumed as a conservative extension.
-- Full delayed formation/equality soundness is a separate semantic projection.
open import PTSPrelude
open import Cubical.Data.Unit using (Unit; tt)
import CombinatoryExpansionTyping as E
import CombinatoryExpansionRuleProofs as Code
import CombinatoryExpansionRules as Expansion
import CombinatoryExpansionRulesSound as Base
import CombinatoryHeadRules as Heads
import CombinatoryEqualityRules as Earlier
import ChurchRuleSyntax as Rule
import ChurchRuleSemantics as Model
open import CombinatoryRawExpansionSemantics
open import CombinatoryRawExpansionRecovery
import CombinatoryIntrinsicRules as Intrinsic
import CombinatoryIntrinsicEqualityRules as Equality
import CombinatoryDelayedPointRules as Points
import CombinatoryDelayedRepresentationRules as Representation
import CombinatoryDelayedLawRules as Laws
import CombinatoryDelayedFormationRules as Formation

base-methods : Model.Methods Semantic Expansion.schemas
base-methods = Model.append {P = Semantic} {rs = Heads.schemas} {ss = Expansion.new-schemas} (Model.append {P = Semantic} {rs = Earlier.schemas} {ss = Heads.new-schemas} Base.earlier-methods Base.head-methods) Base.expansion-methods

intrinsic-new : Model.Methods Semantic Intrinsic.new-schemas
intrinsic-new = (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , (λ σ ps → tt) , tt

intrinsic-methods : Model.Methods Semantic Intrinsic.schemas
intrinsic-methods = Model.append {P = Semantic} {rs = Expansion.schemas} {ss = Intrinsic.new-schemas} base-methods intrinsic-new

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

typing : ∀ {n} {Γ : E.Context n} {t A : E.Shape n}
  → Rule.Derivation Formation.rules (Code.typed (Code.context Γ) (Code.term t) (Code.term A))
  → E.Typing Γ t A
typing p = recover-typing (Model.interpret model p)

equality : ∀ {n} {t u : E.Shape n}
  → Rule.Derivation Formation.rules (Code.equal (Code.term t) (Code.term u))
  → E.Equal t u
equality p = recover-equality (Model.interpret model p)

wellformed : ∀ {n} {Γ : E.Context n}
  → Rule.Derivation Formation.rules (Code.wellformed (Code.context Γ))
  → E.WellFormed Γ
wellformed p = recover-wellformed (Model.interpret model p)

substitution : ∀ {n m} {Γ : E.Context n} {Δ : E.Context m} {σ : E.Images n m}
  → Rule.Derivation Formation.rules (Code.typed-sub (Code.context Γ) (Code.context Δ) (Code.images σ))
  → E.Substitution Γ Δ σ
substitution p = recover-substitution (Model.interpret model p)
