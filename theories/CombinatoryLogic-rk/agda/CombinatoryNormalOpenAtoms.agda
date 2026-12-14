{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalOpenAtoms where

open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryAnnotatedBracketProofs as BP
import CombinatoryCanonicalAtoms as Atoms
import CombinatoryNormalAlgebra as N
import CombinatoryNormalValues as V
import CombinatoryNormalRenaming as Rename
import CombinatoryNormalAllAtoms as Closed
import CombinatoryInferredResult as Infer
import CombinatoryRawBracket as Raw
import CombinatorySourceEquality as Eq
import CombinatorySourceRenaming as EqRename
import DependentBracketImages as I
import NativeTyping as Native
import BoundedReduction as R
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

pure : A.CatalogueAtom → Infer.Inferred n
pure h = Infer.inferred (T.rename (λ ()) (V.code (Closed.value h)))
  (T.rename (λ ()) (V.classifier (Closed.value h))) (V.Value.rank (Closed.value h))

module In (Γ : Native.Context n) (Δ : C.Context n) where
  private
    ρ : Rename.Renaming Native.empty Atoms.empty Γ Δ
    ρ = Rename.context-map (λ ()) (λ ()) (λ ())
  value : A.CatalogueAtom → V.Value Γ Δ
  value h = V.value (V.Value.rank (Closed.value h))
    (Rename.Along.type ρ (V.Value.type (Closed.value h)))
    (Rename.Along.term ρ (V.Value.term (Closed.value h)))
  data-exact : (h : A.CatalogueAtom)
    → Infer.inferred (V.code (value h)) (V.classifier (value h)) (V.Value.rank (value h)) ≡ pure h
  data-exact h = refl
  abstract
    read-agrees : (h : A.CatalogueAtom) → N.read-term (V.Value.term (value h)) ≡ I.expand (Raw.atom-code h)
    read-agrees h = Rename.Along.read-term ρ (V.Value.term (Closed.value h))
      ∙ cong (R.rename (λ ())) (Closed.read-agrees h)
      ∙ sym (I.expand-rename (λ ()) (Raw.atom-code h))
      ∙ cong I.expand (BP.atom-rename (λ ()) h)
    source : (h : A.CatalogueAtom) → Eq._≈_ (Raw.atom-code h) (Raw.erase (V.code (value h)))
    source h = subst2 Eq._≈_ (BP.atom-rename (λ ()) h)
      (sym (BP.erase-rename (λ ()) (V.code (Closed.value h))))
      (EqRename.rename (λ ()) (Closed.Certificate.source h))
