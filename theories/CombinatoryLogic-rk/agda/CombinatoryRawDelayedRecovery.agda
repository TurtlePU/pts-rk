{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRawDelayedRecovery where

-- Agreement with exact scoped expansion follows by interpreting the actual
-- independently constructed finite representation certificates. This reuses
-- their structural fold and does not assume completeness of the full model.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import CatalogueStages as St
import ChurchRuleSyntax as Rule
import ChurchRuleExtension as Extension
import CombinatoryDelayedSyntax as D
import CombinatoryDelayedExpansion as X
import CombinatoryDelayedRepresentationRules as Rules
import CombinatoryDelayedLawRules as Laws
import CombinatoryDelayedFormationRules as Formation
import CombinatoryDelayedRepresentationProofs as Code
import CombinatoryExpansionRuleProofs as Expansion
import CombinatoryExpansionTyping as E
import CombinatoryRawAnnotatedData as A
import CombinatoryRawDelayedData as Raw
import CombinatoryRawDelayedExpansionSoundness as Sound
import CombinatoryRawExpansionRecovery as Recovery
open import CombinatoryRawExpansionData hiding (substitution)
private variable n m : Nat

lift-proof : ∀ {J} → Rule.Derivation Rules.rules J → Rule.Derivation Formation.rules J
lift-proof p = Extension.extend Laws.schemas Formation.new-schemas
  (Extension.extend Rules.schemas Laws.new-schemas p)

context : (Γ : D.Context n) → Raw.context (D.context Γ) ≡ A.raw-list (Expansion.context (X.context Γ))
context Γ = Sound.context (lift-proof (Code.context Γ))
type : (A : D.Type n) → Raw.type (D.type A) ≡ decode (Expansion.term (X.type A))
type A = Sound.type (lift-proof (Code.type A))
term : (t : D.Term n) → Raw.term (D.term t) ≡ decode (Expansion.term (X.term t))
term t = Sound.term (lift-proof (Code.term t))
substitution : (σ : D.Substitution n m) → Raw.images (D.substitution σ) ≡ A.raw-list (Expansion.images (X.substitution σ))
substitution σ = Sound.images (lift-proof (Code.substitution σ))

type-exact : (A : D.Type n) → read (canonical n) (Raw.type (D.type A)) ≡ X.type A
type-exact {n = n} A = cong (read (canonical n)) (type A) ∙ Recovery.expand-term (X.type A)
term-exact : (t : D.Term n) → read (canonical n) (Raw.term (D.term t)) ≡ X.term t
term-exact {n = n} t = cong (read (canonical n)) (term t) ∙ Recovery.expand-term (X.term t)
substitution-exact : (σ : D.Substitution n m) (i : Fin m)
  → read (canonical n) (Raw.sub (D.substitution σ) (St.index i)) ≡ E.at (X.substitution σ) i
substitution-exact {n = n} σ i = cong (λ ts → read (canonical n) (Raw.at ts (St.index i))) (substitution σ)
  ∙ cong (read (canonical n)) (Raw.raw-at (Expansion.images (X.substitution σ)) (St.index i))
  ∙ Recovery.image-agrees (X.substitution σ) i

functional-type : ∀ {t u v} → Rule.Derivation Formation.rules (Code.expanded-type t u)
  → Rule.Derivation Formation.rules (Code.expanded-type t v) → decode u ≡ decode v
functional-type p q = sym (Sound.type p) ∙ Sound.type q
functional-term : ∀ {t u v} → Rule.Derivation Formation.rules (Code.expanded-term t u)
  → Rule.Derivation Formation.rules (Code.expanded-term t v) → decode u ≡ decode v
functional-term p q = sym (Sound.term p) ∙ Sound.term q
functional-context : ∀ {t u v} → Rule.Derivation Formation.rules (Code.expanded-context t u)
  → Rule.Derivation Formation.rules (Code.expanded-context t v) → A.raw-list u ≡ A.raw-list v
functional-context p q = sym (Sound.context p) ∙ Sound.context q
functional-substitution : ∀ {t u v} → Rule.Derivation Formation.rules (Code.expanded-sub t u)
  → Rule.Derivation Formation.rules (Code.expanded-sub t v) → A.raw-list u ≡ A.raw-list v
functional-substitution p q = sym (Sound.images p) ∙ Sound.images q
