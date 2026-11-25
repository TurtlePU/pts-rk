{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedDirectComprehension where

-- The four comprehension laws construct both typed endpoints. These are
-- substitution beta/eta laws; no eta equation for terms is introduced.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import BoundedReduction as Raw
import CombinatoryDelayedSyntax as D
import CombinatoryDelayedExpansion as X
open import CombinatoryDelayedDirectCertificates
import CombinatoryDelayedDirectPoints as P
import CombinatoryDelayedDirectActions as Action
import CombinatoryDelayedDirectData as Data
import CombinatoryExpansionTyping as E
private variable n m l : Nat

weakening-pair : {Γ : D.Context n} {Δ : D.Context m} {a : Nat} {A : D.Type m}
  {σ : D.Substitution n m} {t : D.Term n}
  → Sub Γ Δ σ → Form Δ a A → Has Γ t a (D.Type.action Δ A σ)
  → SubEq Γ Δ (D.Substitution.compose (D.Context.extend Δ a A)
      (D.Substitution.pair a A σ t) (D.Substitution.weakening Δ a A)) σ
weakening-pair {m = m} {Γ} {Δ} {a} {A} {σ} {t} s p h = sub-equal
  (P.sub-compose (P.sub-pair s p h) (P.sub-weakening p)) s
  (λ i → Data.equal-path (Data.map-at (E.at (E.cons (X.term t) (X.substitution σ)))
      (X.tabulate m (λ j → Raw.var (fsuc j))) i
    ∙ cong (Raw.replace (E.at (E.cons (X.term t) (X.substitution σ))))
      (P.tabulate-at m (λ j → Raw.var (fsuc j)) i)))

newest-pair : {Γ : D.Context n} {Δ : D.Context m} {a : Nat} {A : D.Type m}
  {σ : D.Substitution n m} {t : D.Term n}
  → Sub Γ Δ σ → Form Δ a A → Has Γ t a (D.Type.action Δ A σ)
  → TermEq Γ (D.Term.action (D.Context.extend Δ a A) D.Term.newest (D.Substitution.pair a A σ t))
      a (D.Type.action (D.Context.extend Δ a A) (D.Type.action Δ A (D.Substitution.weakening Δ a A))
        (D.Substitution.pair a A σ t)) t a (D.Type.action Δ A σ)
newest-pair s p h = term-equal
  (P.term-action (P.term-newest p) (P.sub-pair s p h)) h E.reflexivity

pair-eta : {Γ : D.Context n} {Δ : D.Context m} {a : Nat} {A : D.Type m}
  {σ : D.Substitution n (suc m)}
  → Form Δ a A → Sub Γ (D.Context.extend Δ a A) σ
  → SubEq Γ (D.Context.extend Δ a A)
      (D.Substitution.pair a A
        (D.Substitution.compose (D.Context.extend Δ a A) σ (D.Substitution.weakening Δ a A))
        (D.Term.action (D.Context.extend Δ a A) D.Term.newest σ)) σ
pair-eta {m = m} {Γ} {Δ} {a} {A} {σ} p s = sub-equal
  (P.sub-pair (P.sub-compose s (P.sub-weakening p)) p
    (P.term-convert (P.term-action (P.term-newest p) s)
      (Action.type-composition p s (P.sub-weakening p)))) s
  (λ i → St.fin-cases
    (λ i → E.Equal (E.at (X.substitution
      (D.Substitution.pair a A
        (D.Substitution.compose (D.Context.extend Δ a A) σ (D.Substitution.weakening Δ a A))
        (D.Term.action (D.Context.extend Δ a A) D.Term.newest σ))) i)
      (E.at (X.substitution σ) i)) i E.reflexivity
    (λ j → Data.equal-path (Data.map-at (E.at (X.substitution σ))
        (X.tabulate m (λ k → Raw.var (fsuc k))) j
      ∙ cong (Raw.replace (E.at (X.substitution σ)))
        (P.tabulate-at m (λ k → Raw.var (fsuc k)) j))))

pair-composition : {Γ : D.Context n} {Δ : D.Context m} {Θ : D.Context l}
  {a : Nat} {A : D.Type l} {σ : D.Substitution m l} {t : D.Term m} {υ : D.Substitution n m}
  → Form Θ a A → Sub Δ Θ σ → Has Δ t a (D.Type.action Θ A σ) → Sub Γ Δ υ
  → SubEq Γ (D.Context.extend Θ a A)
      (D.Substitution.compose Δ υ (D.Substitution.pair a A σ t))
      (D.Substitution.pair a A (D.Substitution.compose Δ υ σ) (D.Term.action Δ t υ))
pair-composition p s h v = sub-equal
  (P.sub-compose v (P.sub-pair s p h))
  (P.sub-pair (P.sub-compose v s) p
    (P.term-convert (P.term-action h v) (Action.type-composition p v s)))
  (λ i → E.reflexivity)
