{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryBoundedScopedData where

-- Exact data agreement at the scoped endpoints. Raw intermediate fields may
-- be malformed; this recovery uses only the literal endpoints' syntax.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
open import FiniteSyntax using (Fin)
import CatalogueStages as St
import BoundedReduction as R
import CombinatoryExpansionTyping as E
import CombinatoryExpansionSubstitutions as Finite
import CombinatoryRankedExpansionContexts as Ranked
import CombinatoryIntrinsicCertificates as Old
import CombinatoryIntrinsicRuleProofs as OldCode
import CombinatoryDelayedSyntax as D
import CombinatoryDelayedExpansion as X
import CombinatoryDelayedDirectCertificates as Direct
import CombinatoryDataTree
import CombinatoryRawExpansionData as Raw
import CombinatoryRawAnnotatedData as A
import CombinatoryRawAnnotatedRecovery as Ann
import CombinatoryRawDelayedData as L
import CombinatoryRawDelayedRecovery as Recovery
import CombinatoryRawDelayedContexts as C
import CombinatoryBoundedContexts as B
import CombinatoryBoundedReification as Sub
import CombinatoryBoundedContextReification as Reify
private variable n m : Nat

Package : Set
Package = Σ Nat Ranked.Context
pack : (c : B.Context) → Package
pack c = B.scope c , Reify.ranked c
extend : Package → Nat → Raw.Term → Package
extend (n , Γ) r A = suc n , Ranked.extend Γ r (Raw.read (Raw.canonical n) A)

extend-agrees : (c : B.Context) (Γ : Ranked.Context n) → pack c ≡ (n , Γ)
  → (a b : Nat) (A : Raw.Term) (T : E.Shape n) → a ≡ b
  → Raw.read (Raw.canonical n) A ≡ T → pack (B.extend c a A) ≡ (suc n , Ranked.extend Γ b T)
extend-agrees {n = n} c Γ p a b A T e q = cong (λ pk → extend pk a A) p
  ∙ cong₂ (λ r t → suc n , Ranked.extend Γ r t) e q

old : (Γ : Old.Context n) → pack (C.old (OldCode.context Γ)) ≡ (n , Ranked.old Γ)
old Old.empty = refl
old (Old.extend {n = n} Γ r A) = extend-agrees (C.old (OldCode.context Γ)) (Ranked.old Γ) (old Γ)
  (Raw.number (CombinatoryDataTree.number r)) r (A.annotated (CombinatoryDataTree.annotated A)) (Old.expand A)
  (Raw.number-quoted r) (Ann.expand-annotated A)

context : (Γ : D.Context n) → pack (C.context (D.context Γ)) ≡ (n , Direct.context Γ)
context (D.Context.base Γ) = old Γ
context (D.Context.extend {n = n} Γ r A) = extend-agrees (C.context (D.context Γ)) (Direct.context Γ) (context Γ)
  (Raw.number (CombinatoryDataTree.number r)) r (L.type (D.type A)) (X.type A)
  (Raw.number-quoted r) (Recovery.type-exact A)

at-good : (c : B.Context) (Γ : Ranked.Context n) → pack c ≡ (n , Γ) → B.Good c → Ranked.Good Γ
at-good c Γ p g = subst (λ pk → Ranked.Good (snd pk)) p (Reify.good g)

at-typed : (c : B.Context) (Γ : Ranked.Context n) → pack c ≡ (n , Γ)
  → (t A : Raw.Term) (u T : E.Shape n)
  → Raw.read (Raw.canonical n) t ≡ u → Raw.read (Raw.canonical n) A ≡ T
  → B.Typed c t A → E.Typing (Ranked.erase Γ) u T
at-typed c Γ p t A u T pt pA h = subst2 (E.Typing (Ranked.erase Γ)) pt pA
  (subst (λ pk → E.Typing (Ranked.erase (snd pk)) (Raw.read (Raw.canonical (fst pk)) t) (Raw.read (Raw.canonical (fst pk)) A)) p
    (subst (λ Δ → E.Typing Δ (Raw.read (Raw.canonical (B.scope c)) t) (Raw.read (Raw.canonical (B.scope c)) A))
      (sym (Reify.erase-ranked c)) (h (B.under c) (Raw.canonical (B.scope c)) (B.canonical-valid c))))

at-equal : (c : B.Context) (Γ : Ranked.Context n) → pack c ≡ (n , Γ)
  → (t u : Raw.Term) (T V : E.Shape n)
  → Raw.read (Raw.canonical n) t ≡ T → Raw.read (Raw.canonical n) u ≡ V
  → B.Equal c t u → E.Equal T V
at-equal c Γ p t u T V pt pu e = subst2 E.Equal pt pu
  (subst (λ pk → E.Equal (Raw.read (Raw.canonical (fst pk)) t) (Raw.read (Raw.canonical (fst pk)) u)) p
    (e (B.under c) (Raw.canonical (B.scope c)) (B.canonical-valid c)))

SubstitutionAt : Package → Package → A.Terms → Set
SubstitutionAt c d ss = E.Substitution (Ranked.erase (snd c)) (Ranked.erase (snd d))
  (Finite.images (fst d) (λ i → Raw.read (Raw.canonical (fst c)) (L.at ss (St.index i))))
at-substitution : (c d : B.Context) (Γ : Ranked.Context n) (Δ : Ranked.Context m)
  → pack c ≡ (n , Γ) → pack d ≡ (m , Δ) → (ss : A.Terms) → B.Sub c d (L.at ss)
  → SubstitutionAt (n , Γ) (m , Δ) ss
at-substitution c d Γ Δ p q ss h = transport (λ i → SubstitutionAt (p i) (q i) ss)
  (subst2 (λ G H → E.Substitution G H
     (Finite.images (B.scope d) (λ i → Raw.read (Raw.canonical (B.scope c)) (L.at ss (St.index i)))))
    (sym (Reify.erase-ranked c)) (sym (Reify.erase-ranked d)) (Sub.realize-sub c d ss h))

open import Cubical.Foundations.Prelude using (substRefl)
PackageEq : Package → Package → Set
PackageEq c d = Σ (fst c ≡ fst d) (λ p → Ranked.Equal (subst Ranked.Context p (snd c)) (snd d))
at-context : (c d : B.Context) (Γ Δ : Ranked.Context n)
  → pack c ≡ (n , Γ) → pack d ≡ (n , Δ) → B.ContextEq c d → Ranked.Equal Γ Δ
at-context {n = n} c d Γ Δ p q e =
  let relation = Reify.context-equality e
      moved = subst2 PackageEq p q (Reify.ScopeEq.scope relation , Reify.ScopeEq.related relation)
      erased = cong (λ z → subst Ranked.Context z Γ) (isSetℕ n n (fst moved) refl)
        ∙ substRefl {B = Ranked.Context} Γ
  in subst (λ Θ → Ranked.Equal Θ Δ) erased (snd moved)
