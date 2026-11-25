{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryGeneratedSubstitutions where

-- Independent typed substitutions are finite dependent tuples. A last
-- image is checked against the already constructed tail's direct action,
-- so the typing certificate is not a circular simultaneous condition.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import CatalogueStages as Stage
import CombinatoryAnnotatedCode as A
import CombinatoryNormalContextData as Data
import CombinatoryNormalDeduction as G
import CombinatoryGeneratedNormal as N
import CombinatoryMetadataHereditary as H
import CombinatoryPrefixReannotation as Prefix
private module T = A.Syntax A.CatalogueAtom
private variable n m r : Nat

snoc : (Fin m → T.Code n) → T.Code n → Fin (suc m) → T.Code n
snoc σ x i = Stage.fin-cases (λ _ → T.Code _) i x σ

reindex : Data.Telescope n → Data.Telescope m → (Fin m → T.Code n) → T.Code m → T.Code n
reindex Γ Δ σ A = Prefix.extract (T.universe zero) (H.hereditary (Data.budget Δ) (Data.declarations Γ) σ A)

data Valid (Γ : Data.Telescope n) : {m : Nat} (Δ : Data.Telescope m) → (Fin m → T.Code n) → Set where
  empty : Valid Γ Data.empty (λ ())
  extend : {Δ : Data.Telescope m} {σ : Fin m → T.Code n} {D : T.Code m} {x : T.Code n}
    → Valid Γ Δ σ → G.Form Δ r D → G.Has Γ r (reindex Γ Δ σ D) x
    → Valid Γ (Data.extend Δ r D) (snoc σ x)

record Sub (Γ : N.Con n) (Δ : N.Con m) : Set where
  constructor substitution
  field
    images : Fin m → T.Code n
    .valid : Valid (N.Con.telescope Γ) (N.Con.telescope Δ) images
