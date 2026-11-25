{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRawAnnotatedRecovery where

-- Literal scoped endpoints agree with the independent intrinsic expansion.
-- Two arbitrary certified raw outputs have identical interpreted data; this
-- is derived from finite-rule soundness, not a source functionality premise.
open import PTSPrelude
import ChurchRuleSyntax as Rule
import CombinatoryDelayedFormationRules as Rules
import CombinatoryIntrinsicCertificates as Old
import CombinatoryIntrinsicRuleProofs as Code
import CombinatoryExpansionRuleProofs as Expansion
import CombinatoryDataTree as D
import CombinatoryRawAnnotatedData as A
import CombinatoryRawAnnotatedSoundness as Sound
import CombinatoryRawExpansionRecovery as Recovery
open import CombinatoryRawExpansionData
private variable n : Nat

quoted : (t : Old.Code.Code n)
  → A.annotated (D.annotated t) ≡ decode (Expansion.term (Old.expand t))
quoted t = Sound.expanded (Sound.lift-intrinsic (Code.expand-proof t))

expand-annotated : (t : Old.Code.Code n) → read (canonical n) (A.annotated (D.annotated t)) ≡ Old.expand t
expand-annotated {n = n} t = cong (read (canonical n)) (quoted t) ∙ Recovery.expand-term (Old.expand t)

context-quoted : (Γ : Old.Context n)
  → A.context (Code.context Γ) ≡ A.raw-list (Expansion.context (Old.context Γ))
context-quoted Γ = Sound.context (Sound.lift-intrinsic (Code.context-proof Γ))

images-quoted : ∀ {m} (σ : Old.Images n m)
  → A.images (Code.images σ) ≡ A.raw-list (Expansion.images (Old.images σ))
images-quoted σ = Sound.images (Sound.lift-intrinsic (Code.images-proof σ))

expanded : {t : Old.Code.Code n} {u : D.Tree}
  → Rule.Derivation Rules.rules (Code.expanded (D.annotated t) u)
  → read (canonical n) (decode u) ≡ Old.expand t
expanded {n = n} {t} p = sym (cong (read (canonical n)) (Sound.expanded p)) ∙ expand-annotated t

functional : ∀ {t u v} → Rule.Derivation Rules.rules (Code.expanded t u)
  → Rule.Derivation Rules.rules (Code.expanded t v) → decode u ≡ decode v
functional p q = sym (Sound.expanded p) ∙ Sound.expanded q

context-functional : ∀ {g u v} → Rule.Derivation Rules.rules (Code.context-expanded g u)
  → Rule.Derivation Rules.rules (Code.context-expanded g v) → A.raw-list u ≡ A.raw-list v
context-functional p q = sym (Sound.context p) ∙ Sound.context q

images-functional : ∀ {e u v} → Rule.Derivation Rules.rules (Code.images-expanded e u)
  → Rule.Derivation Rules.rules (Code.images-expanded e v) → A.raw-list u ≡ A.raw-list v
images-functional p q = sym (Sound.images p) ∙ Sound.images q
