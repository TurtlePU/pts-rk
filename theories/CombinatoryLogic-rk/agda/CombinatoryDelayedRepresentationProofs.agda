{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedRepresentationProofs where

-- Every delayed node has an actual finite derivation of its proof-side
-- expansion. The compiler and native typing are absent from this fold.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CombinatoryDelayedSyntax as S
import CombinatoryDelayedExpansion as X
import CombinatoryDelayedRepresentationRules as Rules
import CombinatoryDelayedPointRules as Points
import CombinatoryIntrinsicRules as Old
import CombinatoryIntrinsicEqualityRules as Reference
import CombinatoryIntrinsicRuleProofs as IP
import CombinatoryExpansionRuleProofs as EP
import CombinatoryExpansionTyping as E
import CombinatoryDataTree as D
import BoundedReduction as Raw
import ChurchRuleSyntax as R
import ChurchRuleExtension as Extension
open import CombinatoryImageRules using (Tuple; []; _∷_; lookup; one; two)
private variable n m l : Nat

expanded-context expanded-type expanded-term expanded-sub shift-images identity-images equal-images
  : D.Tree → D.Tree → D.Tree
expanded-context g d = D.tag 48 (D.field2 g d)
expanded-type a t = D.tag 49 (D.field2 a t)
expanded-term a t = D.tag 50 (D.field2 a t)
expanded-sub s t = D.tag 51 (D.field2 s t)
shift-images s t = D.tag 52 (D.field2 s t)
identity-images g s = D.tag 53 (D.field2 g s)
equal-images s t = D.tag 55 (D.field2 s t)
map-images : D.Tree → D.Tree → D.Tree → D.Tree
map-images s t u = D.tag 54 (D.field3 s t u)

lift : {J : D.Tree} → R.Derivation Old.rules J → R.Derivation Rules.rules J
lift p = Extension.extend Points.schemas Rules.new-schemas
  (Extension.extend Reference.schemas Points.new-schemas
    (Extension.extend Old.schemas Reference.new-schemas p))

shift : E.Images n m → E.Images (suc n) m
shift E.nil = E.nil
shift (E.cons t σ) = E.cons (Raw.shift t) (shift σ)

shift-tabulate : (m : Nat) (ρ : Fin m → Fin n)
  → shift (X.tabulate m (λ i → Raw.var (ρ i))) ≡ X.tabulate m (λ i → Raw.var (fsuc (ρ i)))
shift-tabulate zero ρ = refl
shift-tabulate (suc m) ρ = cong (E.cons (Raw.var (fsuc (ρ fzero))))
  (shift-tabulate m (λ i → ρ (fsuc i)))

shift-proof : (σ : E.Images n m)
  → R.Derivation Rules.rules (shift-images (EP.images σ) (EP.images (shift σ)))
shift-proof E.nil = Rules.run-shift-empty (λ ()) (λ ())
shift-proof (E.cons t σ) = Rules.run-shift-cons
  (lookup (EP.term t ∷ EP.images σ ∷ EP.term (Raw.shift t) ∷ EP.images (shift σ) ∷ []))
  (two (lift (IP.lift-proof (EP.rename-proof EP.shift t))) (shift-proof σ))

identity-proof : (Γ : E.Context n)
  → R.Derivation Rules.rules (identity-images (EP.context Γ) (EP.images (X.tabulate n Raw.var)))
identity-proof E.empty = Rules.run-identity-empty (λ ()) (λ ())
identity-proof (E.extend {n = n} Γ A) = Rules.run-identity-extend
  (lookup (EP.term A ∷ EP.context Γ ∷ EP.images (X.tabulate n Raw.var)
    ∷ EP.images (X.tabulate n (λ i → Raw.var (fsuc i))) ∷ []))
  (two (identity-proof Γ)
    (subst (λ σ → R.Derivation Rules.rules (shift-images (EP.images (X.tabulate n Raw.var)) (EP.images σ)))
      (shift-tabulate n (λ i → i)) (shift-proof (X.tabulate n Raw.var))))

map-proof : (σ : E.Images n m) (τ : E.Images m l)
  → R.Derivation Rules.rules (map-images (EP.images σ) (EP.images τ) (EP.images (X.map (E.at σ) τ)))
map-proof σ E.nil = Rules.run-map-empty (lookup (EP.images σ ∷ [])) (λ ())
map-proof σ (E.cons t τ) = Rules.run-map-cons
  (lookup (EP.images σ ∷ EP.term t ∷ EP.images τ ∷ EP.term (Raw.replace (E.at σ) t)
    ∷ EP.images (X.map (E.at σ) τ) ∷ []))
  (two (lift (IP.lift-proof (EP.replace-proof (EP.tuple σ) t))) (map-proof σ τ))

mutual
  context : (Γ : S.Context n)
    → R.Derivation Rules.rules (expanded-context (S.context Γ) (EP.context (X.context Γ)))
  context (S.Context.base Γ) = Rules.run-context-base
    (lookup (IP.context Γ ∷ EP.context (X.context (S.Context.base Γ)) ∷ []))
    (one (lift (IP.context-proof Γ)))
  context (S.Context.extend Γ r A) = Rules.run-context-extend
    (lookup (S.context Γ ∷ D.number r ∷ S.type A ∷ EP.context (X.context Γ) ∷ EP.term (X.type A) ∷ []))
    (two (context Γ) (type A))

  type : (A : S.Type n)
    → R.Derivation Rules.rules (expanded-type (S.type A) (EP.term (X.type A)))
  type (S.Type.base A) = Rules.run-type-base
    (lookup (D.annotated A ∷ EP.term (X.type (S.Type.base A)) ∷ [])) (one (lift (IP.expand-proof A)))
  type (S.Type.universe r) = Rules.run-type-universe (lookup (D.number r ∷ [])) (λ ())
  type (S.Type.product a b A B) = Rules.run-type-product
    (lookup (D.number a ∷ D.number b ∷ S.type A ∷ S.type B ∷ EP.term (X.type A) ∷ EP.term (X.type B) ∷ []))
    (two (type A) (type B))
  type (S.Type.decode r t) = Rules.run-type-decode
    (lookup (D.number r ∷ S.term t ∷ EP.term (X.term t) ∷ [])) (one (term t))
  type (S.Type.action Δ A σ) = Rules.run-type-action
    (lookup (S.context Δ ∷ S.type A ∷ S.substitution σ ∷ EP.term (X.type A) ∷ EP.images (X.substitution σ)
      ∷ EP.term (X.type (S.Type.action Δ A σ)) ∷ []))
    (IP.cons-proof (type A) (IP.cons-proof (substitution σ)
      (one (lift (IP.lift-proof (EP.replace-proof (EP.tuple (X.substitution σ)) (X.type A)))))))

  term : (t : S.Term n)
    → R.Derivation Rules.rules (expanded-term (S.term t) (EP.term (X.term t)))
  term (S.Term.base t) = Rules.run-term-base
    (lookup (D.annotated t ∷ EP.term (X.term (S.Term.base t)) ∷ [])) (one (lift (IP.expand-proof t)))
  term (S.Term.universe r) = Rules.run-term-universe (lookup (D.number r ∷ [])) (λ ())
  term S.Term.newest = Rules.run-term-newest (λ ()) (λ ())
  term (S.Term.application a b A B f x) = Rules.run-term-application
    (lookup (D.number a ∷ D.number b ∷ S.type A ∷ S.type B ∷ S.term f ∷ S.term x
      ∷ EP.term (X.term f) ∷ EP.term (X.term x) ∷ [])) (two (term f) (term x))
  term (S.Term.action Δ t σ) = Rules.run-term-action
    (lookup (S.context Δ ∷ S.term t ∷ S.substitution σ ∷ EP.term (X.term t) ∷ EP.images (X.substitution σ)
      ∷ EP.term (X.term (S.Term.action Δ t σ)) ∷ []))
    (IP.cons-proof (term t) (IP.cons-proof (substitution σ)
      (one (lift (IP.lift-proof (EP.replace-proof (EP.tuple (X.substitution σ)) (X.term t)))))))

  substitution : (σ : S.Substitution n m)
    → R.Derivation Rules.rules (expanded-sub (S.substitution σ) (EP.images (X.substitution σ)))
  substitution (S.Substitution.base σ) = Rules.run-sub-base
    (lookup (IP.images σ ∷ EP.images (X.substitution (S.Substitution.base σ)) ∷ []))
    (one (lift (IP.images-proof σ)))
  substitution (S.Substitution.empty Γ) = Rules.run-sub-empty (lookup (S.context Γ ∷ [])) (λ ())
  substitution {n} (S.Substitution.identity Γ) = Rules.run-sub-identity
    (lookup (S.context Γ ∷ EP.context (X.context Γ) ∷ EP.images (X.tabulate n Raw.var) ∷ []))
    (two (context Γ) (identity-proof (X.context Γ)))
  substitution (S.Substitution.weakening {n = n} Γ r A) = Rules.run-sub-weakening
    (lookup (S.context Γ ∷ D.number r ∷ S.type A ∷ EP.context (X.context Γ)
      ∷ EP.images (X.tabulate n Raw.var) ∷ EP.images (X.tabulate n (λ i → Raw.var (fsuc i))) ∷ []))
    (IP.cons-proof (context Γ) (IP.cons-proof (identity-proof (X.context Γ))
      (one (subst (λ σ → R.Derivation Rules.rules (shift-images (EP.images (X.tabulate n Raw.var)) (EP.images σ)))
        (shift-tabulate n (λ i → i)) (shift-proof (X.tabulate n Raw.var))))))
  substitution (S.Substitution.pair r A σ t) = Rules.run-sub-pair
    (lookup (D.number r ∷ S.type A ∷ S.substitution σ ∷ S.term t
      ∷ EP.images (X.substitution σ) ∷ EP.term (X.term t) ∷ [])) (two (substitution σ) (term t))
  substitution (S.Substitution.compose Δ σ τ) = Rules.run-sub-compose
    (lookup (S.context Δ ∷ S.substitution σ ∷ S.substitution τ ∷ EP.images (X.substitution σ)
      ∷ EP.images (X.substitution τ) ∷ EP.images (X.substitution (S.Substitution.compose Δ σ τ)) ∷ []))
    (IP.cons-proof (substitution σ) (IP.cons-proof (substitution τ)
      (one (map-proof (X.substitution σ) (X.substitution τ)))))
