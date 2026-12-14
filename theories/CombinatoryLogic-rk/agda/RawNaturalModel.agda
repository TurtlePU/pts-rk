{-# OPTIONS --cubical --safe --guardedness #-}
module RawNaturalModel where
open import PTSPrelude
import GenericNaturalModel as G
import NormalizedNaturalModel as M

Model : Set
Model = G.Model M.Con M.Ty M.Tm M.Sub M.ε (λ Γ {r} A → M.ext Γ {r} A)
module Model (m : Model) where
  open G.Model m public
