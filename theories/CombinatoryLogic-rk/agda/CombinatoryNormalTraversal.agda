{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalTraversal where

-- A total structural traversal of the binder-free enriched source tree.
-- execute is independent pure data. The proof recursion separately constructs
-- canonical/proper/original-typed evidence and source equality for that output.
open import PTSPrelude
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryNormalAlgebra as N
import CombinatoryNormalValues as V
import CombinatoryNormalDeclarations as D
import CombinatoryNormalOpenAtoms as Atom
import CombinatoryNormalTraversalApplication as Apply
import CombinatoryNativeAnnotations as Ann
import CombinatoryInferredResult as Infer
import CombinatoryRawBracket as Erase
import CombinatorySourceEquality as Eq
import NativeTyping as Native
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

execute : C.Context n → T.Code n → Infer.Inferred n
execute Δ (T.universe i) = Infer.universe i
execute Δ (T.atom h) = Atom.pure h
execute Δ (T.var i) = Infer.free Δ i
execute Δ (T.application a b D E f x) = Apply.apply-data Δ a b
  (Infer.Inferred.term (execute Δ D)) (Infer.Inferred.term (execute Δ E))
  (Infer.Inferred.term (execute Δ f)) (Infer.Inferred.term (execute Δ x))

record Result (Γ : Native.Context n) (Δ : C.Context n) (t : T.Code n) : Set where
  constructor result
  field
    value : V.Value Γ Δ
    forward : Raw.Steps (Ann.expand t) (N.read-term (V.Value.term value))
    source : Eq._≈_ (Erase.erase t) (Erase.erase (V.code value))
    computes : Infer.inferred (V.code value) (V.classifier value) (V.Value.rank value) ≡ execute Δ t

complete : {Γ : Native.Context n} {Δ : C.Context n} (wf : Native.WellFormed Γ)
  → D.Declarations Γ Δ → {t : T.Code n} → Ann.Coherent Γ t → Result Γ Δ t
complete wf ds (Ann.universe i) = result (V.pack (N.as-term (N.universe i))) Raw.done Eq.refl≈ refl
complete {Γ = Γ} {Δ} wf ds (Ann.atom h) = result (Atom.In.value Γ Δ h)
  (subst (Raw.Steps (Ann.expand (T.atom h))) (sym (Atom.In.read-agrees Γ Δ h)) Raw.done)
  (Atom.In.source Γ Δ h) (Atom.In.data-exact Γ Δ h)
complete wf ds (Ann.free i) = result (D.lookup ds i) Raw.done Eq.refl≈ refl
complete {Γ = Γ} {Δ} wf ds (Ann.application {a} {b} {D} {E} {f} {x} cD cE cf cx hD hE hf hx) =
  result Step.value Step.forward
    (Eq.trans≈ (Eq.application (Result.source rf) (Result.source rx)) Step.source)
    (Step.data-exact ∙ λ i → Apply.apply-data Δ a b (dD i) (dE i) (df i) (dx i))
  where
  rD = complete wf ds cD
  rE = complete wf ds cE
  rf = complete wf ds cf
  rx = complete wf ds cx
  module Step = Apply.Application wf (Ann.expand D) (Ann.expand E) (Ann.expand f) (Ann.expand x)
    (Result.value rD) (Result.value rE) (Result.value rf) (Result.value rx)
    (Result.forward rD) (Result.forward rE) (Result.forward rf) (Result.forward rx) hD hE hf hx
  dD = cong Infer.Inferred.term (Result.computes rD)
  dE = cong Infer.Inferred.term (Result.computes rE)
  df = cong Infer.Inferred.term (Result.computes rf)
  dx = cong Infer.Inferred.term (Result.computes rx)
