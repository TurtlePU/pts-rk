{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalDeclarationExtension where

open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CombinatoryAnnotatedBracket as C
import CombinatoryNormalAlgebra as N
import CombinatoryNormalDeclarations as D
import CombinatoryNormalValues as V
import CatalogueStages as Stage
import NativeTyping as Native
import BoundedReduction as Raw
private variable n a : Nat

extend : {Γ : Native.Context n} {Δ : C.Context n}
  → D.Declarations Γ Δ → (A : N.Type Γ Δ a)
  → D.Declarations (N.native-extension A) (N.code-extension A)
extend {Γ = Γ} {Δ} ds A = record
  { evidence = λ i → Stage.fin-cases
      (λ i → N.TypeEvidence (N.native-extension A) (N.code-extension A)
        (fst (N.code-extension A i)) (snd (N.code-extension A i))) i
      (N.Type.evidence (N.weaken-type A A))
      (λ j → N.Type.evidence (N.weaken-type A (V.Value.type (D.lookup ds j))))
  ; typed = λ i → Stage.fin-cases
      (λ i → Native.Typ (N.native-extension A) (Raw.var i)
        (N.read-type (N.normal-type (snd (N.code-extension A i))
          (Stage.fin-cases
            (λ i → N.TypeEvidence (N.native-extension A) (N.code-extension A)
              (fst (N.code-extension A i)) (snd (N.code-extension A i))) i
            (N.Type.evidence (N.weaken-type A A))
            (λ j → N.Type.evidence (N.weaken-type A (V.Value.type (D.lookup ds j)))))))) i
      (N.TermEvidence.typed (N.Term.evidence (N.newest A)))
      (λ j → N.TermEvidence.typed (N.Term.evidence (N.weaken-term A (V.Value.term (D.lookup ds j)))))
  }
