{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalContextRanks where

-- A substitution's hereditary budget is read from its source telescope,
-- never from the proof history of its component values.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Data.Sum using (inr)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
import CatalogueStages as Stage
import CombinatoryNormalContexts as Context
import CombinatoryNormalContextData as Data
import CombinatoryNormalAlgebra as N
import CombinatoryAnnotatedCode as A
import CombinatoryMetadataEnvironments as Env
import NativeTyping as Native
import NativeRanks as Rank
import NativeSubstitution as Sub
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable m n : Nat

level : Context.Telescope n → Fin n → Nat
level Context.empty ()
level (Context.extend Γ r D) i = Stage.fin-cases (λ _ → Nat) i r (level Γ)

budget : Context.Telescope n → Nat
budget = Data.budget

level-bound : (Γ : Context.Telescope n) (i : Fin n) → level Γ i ≤ budget Γ
level-bound Context.empty ()
level-bound (Context.extend Γ r D) i = Stage.fin-cases
  (λ i → level (Context.extend Γ r D) i ≤ budget (Context.extend Γ r D)) i
  (Rank.max-left r (budget Γ)) (λ j → ≤-trans (level-bound Γ j) (Rank.max-right r (budget Γ)))

lookup-sorted : (Γ : Context.Telescope n) → Context.Evidence Γ → (i : Fin n)
  → Native.Typ (Context.decode Γ) (Native.lookup (Context.decode Γ) i) (Raw.U (level Γ i))
lookup-sorted Context.empty e ()
lookup-sorted (Context.extend Γ r D) (e , p) i = Stage.fin-cases
  (λ i → Native.Typ (Context.decode (Context.extend Γ r D))
    (Native.lookup (Context.decode (Context.extend Γ r D)) i) (Raw.U (level (Context.extend Γ r D) i))) i
  (Sub.weakening (subst (λ t → Native.Typ (Context.decode Γ) t (Raw.U r))
    (sym (Context.read-code-correct (N.TypeEvidence.canonical p))) (N.TypeEvidence.sorted p)))
  (λ j → Sub.weakening (lookup-sorted Γ e j))

environment-bound : (Γ : Context.Context m) (Δ : Context.Context n)
  {σ : Fin m → T.Code n} (env : Env.Environment (Context.scope Δ) σ)
  → Sub.TypedSub (Context.native Γ) (Context.native Δ) (Env.values env)
  → Env.Bounded (Context.native Δ) (budget (Context.Context.telescope Γ)) env
environment-bound Γ Δ env typed i = inr
  (level telescope i , level-bound telescope i ,
    Raw.replace (Env.values env) (Native.lookup (Context.native Γ) i) , typed i ,
    Sub.typed-replace typed (lookup-sorted telescope (Context.Context.evidence Γ) i))
  where telescope = Context.Context.telescope Γ
