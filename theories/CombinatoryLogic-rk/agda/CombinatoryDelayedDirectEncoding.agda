{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedDirectEncoding where

-- Every scoped direct certificate has an actual derivation in the complete
-- finite243 table. The constructor fold is structural and the computational
-- payload stays the original delayed binder-free data.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (~_)
import CombinatoryDelayedSyntax as S
import CombinatoryDelayedExpansion as X
open import CombinatoryDelayedDirectCertificates using (Good; Form; Has; Sub; under; under-exact)
import CombinatoryRankedExpansionContexts as Context
import CombinatoryDelayedRepresentationRules as Rep
import CombinatoryDelayedRepresentationProofs as RP
import CombinatoryDelayedPointRules as Point
import CombinatoryDelayedLawRules as Law
import CombinatoryDelayedFormationRules as Rule
import CombinatoryIntrinsicCertificates as Old
import CombinatoryIntrinsicRules as OldRules
import CombinatoryIntrinsicEqualityRules as OldEquality
open import FiniteSyntax using (Fin)
import CombinatoryIntrinsicRuleProofs as IP
import CombinatoryExpansionTyping as E
import CombinatoryExpansionRuleProofs as EP
import CombinatoryDataTree as D
import BoundedReduction as Raw
import ChurchRuleSyntax as R
import ChurchRuleExtension as Extension
open import CombinatoryImageRules using (Tuple; []; _∷_; lookup; one; two)
private variable n m : Nat

valid-context : D.Tree → D.Tree
valid-context Γ = D.tag 40 (D.field1 Γ)
formed : D.Tree → D.Tree → D.Tree → D.Tree
formed Γ r A = D.tag 41 (D.field3 Γ r A)
has : D.Tree → D.Tree → D.Tree → D.Tree → D.Tree
has Γ t r A = D.tag 42 (D.field4 Γ t r A)
substitution : D.Tree → D.Tree → D.Tree → D.Tree
substitution Γ Δ σ = D.tag 43 (D.field3 Γ Δ σ)

lift-representation : {J : D.Tree} → R.Derivation Rep.rules J → R.Derivation Rule.rules J
lift-representation p = Extension.extend Law.schemas Rule.new-schemas (Extension.extend Rep.schemas Law.new-schemas p)
lift-point : {J : D.Tree} → R.Derivation Point.rules J → R.Derivation Rule.rules J
lift-point p = lift-representation (Extension.extend Point.schemas Rep.new-schemas p)

point-index : Fin 157 → Fin 243
point-index i = Extension.include 7 (Extension.include 45 (Extension.include 34 i))
point-agrees : (i : Fin 157) → Rule.rules (point-index i) ≡ Point.rules i
point-agrees i = Extension.agrees Law.schemas Rule.new-schemas (Extension.include 45 (Extension.include 34 i))
  ∙ Extension.agrees Rep.schemas Law.new-schemas (Extension.include 34 i)
  ∙ Extension.agrees Point.schemas Rep.new-schemas i
point-context-extend : Extension.Action Rule.rules Point.context-extend-schema
point-context-extend = Extension.invoke Rule.rules (point-index Point.context-extend-index)
  Point.context-extend-schema (point-agrees Point.context-extend-index)

form-from-good : (Γ : S.Context n) (r : Nat) (A : S.Type n)
  → R.Derivation Rule.rules (valid-context (S.context Γ))
  → E.Typing (under Γ) (X.type A) (Raw.U r)
  → R.Derivation Rule.rules (formed (S.context Γ) (D.number r) (S.type A))
form-from-good Γ r A good typed = Rule.run-type-formation
  (lookup (S.context Γ ∷ D.number r ∷ S.type A ∷ EP.context (X.context Γ) ∷ EP.term (X.type A) ∷ []))
  (IP.cons-proof good (IP.cons-proof (lift-representation (RP.context Γ))
    (IP.cons-proof (lift-representation (RP.type A))
      (one (lift-representation (RP.lift (IP.lift-proof (EP.typing-proof
        (subst (λ Δ → E.Typing Δ (X.type A) (Raw.U r)) (under-exact Γ) typed)))))))))

old-context : (Γ : Old.Context n) → Context.Good (Context.old Γ)
  → R.Derivation Rule.rules (valid-context (S.context (S.Context.base Γ)))
old-context Old.empty g = lift-point (Point.run-context-base (lookup (D.leaf ∷ []))
  (one (Extension.extend OldEquality.schemas Point.new-schemas
    (Extension.extend OldRules.schemas OldEquality.new-schemas (IP.good-proof Old.empty)))))
old-context (Old.extend Γ r A) g =
  let parts = Context.view-good g
      previous = old-context Γ (fst parts)
      declaration = form-from-good (S.Context.base Γ) r (S.Type.base A) previous (snd parts)
  in Rule.run-base-context-extend (lookup (IP.context Γ ∷ D.number r ∷ D.annotated A ∷ []))
    (two previous declaration)

good : (Γ : S.Context n) → Good Γ → R.Derivation Rule.rules (valid-context (S.context Γ))
good (S.Context.base Γ) g = old-context Γ g
good (S.Context.extend Γ r A) g =
  let parts = Context.view-good g
      previous = good Γ (fst parts)
      declaration = form-from-good Γ r A previous (snd parts)
  in point-context-extend (lookup (S.context Γ ∷ D.number r ∷ S.type A ∷ []))
    (two previous declaration)

type : {Γ : S.Context n} {r : Nat} {A : S.Type n} → Form Γ r A
  → R.Derivation Rule.rules (formed (S.context Γ) (D.number r) (S.type A))
type {Γ = Γ} {r} {A} p = form-from-good Γ r A (good Γ (Form.good p)) (Form.sorted p)

term : {Γ : S.Context n} {r : Nat} {A : S.Type n} {t : S.Term n} → Has Γ t r A
  → R.Derivation Rule.rules (has (S.context Γ) (S.term t) (D.number r) (S.type A))
term {Γ = Γ} {r} {A} {t} p = Rule.run-term-formation
  (lookup (S.context Γ ∷ S.term t ∷ D.number r ∷ S.type A ∷ EP.context (X.context Γ)
    ∷ EP.term (X.term t) ∷ EP.term (X.type A) ∷ []))
  (IP.cons-proof (type (Has.classifier p)) (IP.cons-proof (lift-representation (RP.context Γ))
    (IP.cons-proof (lift-representation (RP.term t)) (IP.cons-proof (lift-representation (RP.type A))
      (one (lift-representation (RP.lift (IP.lift-proof (EP.typing-proof
        (subst (λ Δ → E.Typing Δ (X.term t) (X.type A)) (under-exact Γ) (Has.typed p)))))))))))

sub : {Γ : S.Context n} {Δ : S.Context m} {σ : S.Substitution n m} → Sub Γ Δ σ
  → R.Derivation Rule.rules (substitution (S.context Γ) (S.context Δ) (S.substitution σ))
sub {Γ = Γ} {Δ} {σ} p = Rule.run-sub-formation
  (lookup (S.context Γ ∷ S.context Δ ∷ S.substitution σ ∷ EP.context (X.context Γ)
    ∷ EP.context (X.context Δ) ∷ EP.images (X.substitution σ) ∷ []))
  (IP.cons-proof (good Γ (Sub.domain p)) (IP.cons-proof (good Δ (Sub.codomain p))
    (IP.cons-proof (lift-representation (RP.context Γ)) (IP.cons-proof (lift-representation (RP.context Δ))
      (IP.cons-proof (lift-representation (RP.substitution σ))
        (one (lift-representation (RP.lift (IP.lift-proof (EP.substitution-proof
          (transport (λ i → E.Substitution (under-exact Γ i) (under-exact Δ i) (X.substitution σ))
            (Sub.typed p))))))))))))
