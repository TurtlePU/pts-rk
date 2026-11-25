{-# OPTIONS --cubical --safe --guardedness #-}
module NominalSAtomTyping where
open import PTSPrelude
open import NominalModel using (Model)
open import NominalModelCodes using (CodeLaws)
open import NominalModelApplication using (Application)
import NominalModelSClassifier as Comparison
import NominalStructure
import NominalOperations as N
import NormalizedModelAtoms as Atoms
import NativeCombinators as Basis

module Template (m : Model) (laws : CodeLaws m) (op : Application m)
  (Γ : N.Con) (a b c : Nat) where
  module Checked = Comparison.Template m laws op Γ a b c
  open NominalStructure.Structure m
  abstract
    typed : (value : Tm Γ)
      → tyOf value ≡ (Basis.sRank a b c , N.ty (Atoms.SType (N.rawCon Γ) a b c))
      → (g : Checked.Guards) → tyOf value ≡ (Basis.sRank a b c , Checked.typeOfS g)
    typed value base g = base ∙ cong (λ T → Basis.sRank a b c , T) (sym (Checked.comparison g))

  module Atom (value : Tm Γ)
    (base : tyOf value ≡ (Basis.sRank a b c , N.ty (Atoms.SType (N.rawCon Γ) a b c))) where
    type-of : (g : Checked.Guards) → tyOf value ≡ (Basis.sRank a b c , Checked.typeOfS g)
    type-of = typed value base

  At : N.Ty Γ (Basis.sRank a b c) → Set
  At A = Σ (Tm Γ) (λ t → tyOf t ≡ (Basis.sRank a b c , A))

  module Pair (original : At (N.ty (Atoms.SType (N.rawCon Γ) a b c))) where
    value : Tm Γ
    value = fst original
    type-of : (g : Checked.Guards) → tyOf value ≡ (Basis.sRank a b c , Checked.typeOfS g)
    type-of = typed (fst original) (snd original)
