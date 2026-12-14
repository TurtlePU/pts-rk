{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryBoundedCertificateInputs where

-- Ordinary representation lemmas turn already proved raw judgments into
-- bounded semantic judgments. All expansion paths are outputs of the actual
-- finite-rule model; no desired typing/equality conclusion is a premise.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
import BoundedReduction as R
import CombinatoryExpansionTyping as E
import CombinatoryDataTree as D
import CombinatoryRawExpansionData as Raw
import CombinatoryRawExpansionSemantics as Loose
import CombinatoryRawAnnotatedData as A
import CombinatoryRawDelayedData as Lists
import CombinatoryBoundedContexts as B
import CombinatoryBoundedExpansionInputs as Input
import ChurchRuleSyntax as Rule
import CombinatoryDelayedFormationRules as Formation

raw-valid : (c : B.Context) (g : D.Tree) → B.entries c ≡ A.raw-list g
  → ∀ {n} (Γ : E.Context n) (ν : Raw.Environment n) → B.Valid Γ ν c → Loose.Valid Γ ν g
raw-valid c g p Γ ν v = Input.forget g Γ ν
  (subst (Input.Valid Γ ν) p (Input.to-entries c Γ ν v))

typed : (c : B.Context) (g t T : D.Tree) (u A : Raw.Term)
  → B.entries c ≡ A.raw-list g → u ≡ Raw.decode t → A ≡ Raw.decode T
  → Loose.Typed g t T → B.Typed c u A
typed c g t T u A pg pt pT h Γ ν v = subst2 (E.Typing Γ)
  (sym (cong (Raw.read ν) pt)) (sym (cong (Raw.read ν) pT))
  (h Γ ν (raw-valid c g pg Γ ν v))

sorted : (c : B.Context) (g t r : D.Tree) (A : Raw.Term)
  → B.entries c ≡ A.raw-list g → A ≡ Raw.decode t
  → Loose.Typed g t (D.tag zero (D.field1 r)) → B.Sorted c (Raw.number r) A
sorted c g t r A pg pt h Γ ν v = subst (λ u → E.Typing Γ u (R.U (Raw.number r)))
  (sym (cong (Raw.read ν) pt)) (h Γ ν (raw-valid c g pg Γ ν v))

equal : (c : B.Context) (t u : D.Tree) (a b : Raw.Term)
  → a ≡ Raw.decode t → b ≡ Raw.decode u → Loose.Equal t u → B.Equal c a b
equal c t u a b p q e Γ ν v = subst2 E.Equal
  (sym (cong (Raw.read ν) p)) (sym (cong (Raw.read ν) q)) (e ν)

substitution : (c d : B.Context) (g h ts : D.Tree) (ss : A.Terms)
  → B.entries c ≡ A.raw-list g → B.entries d ≡ A.raw-list h → ss ≡ A.raw-list ts
  → Rule.Derivation Formation.rules (D.tag 25 (D.field3 g h ts))
  → B.Sub c d (Lists.at ss)
substitution c d g h ts ss pg ph ps deriv Γ ν v = Input.from-entries d Γ _
  (subst2 (Input.Valid Γ)
    (sym (funExt (λ i → cong (Raw.read ν) (cong (λ xs → Lists.at xs i) ps ∙ Lists.raw-at ts i))))
    (sym ph)
    (Input.typed-sub deriv Γ ν (subst (Input.Valid Γ ν) pg (Input.to-entries c Γ ν v))))
