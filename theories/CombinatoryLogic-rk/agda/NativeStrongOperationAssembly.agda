{-# OPTIONS --cubical --safe --guardedness #-}
module NativeStrongOperationAssembly where

-- Derived operation semantics, assembled before concrete target specialization.
open import PTSPrelude
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT
import StrongCombinatory as C
import StrongContextualGraphInterpretation as Fold
import NativeStrongReadoutAssembly as ReadoutAssembly
import CombinatoryOriginalOperationReadout as Interface
import CombinatoryQuotientTypeCodes as Codes
import CombinatoryQuotientAbstraction as Lambda
import NativeTyping as Native
import NominalOperations as N
open import NominalStructure using (code; body)
import BoundedReduction as Raw

module Assemble (target : Fold.Target) (laws : ReadoutAssembly.PointLaws target) where
  module Readout = ReadoutAssembly.Assemble target laws
  private module Graph = Readout.Graph
  private module Code = Graph.Codes
  private module Point = ReadoutAssembly.PointLaws laws

  abstract
    code-agrees : ∀ {Γ a} (γ : N.Con) (w : fst (Graph.ConGraph Γ γ)) (A : C.Ty Γ a)
      → body (Graph.recTm {Γ = Γ} γ w (Codes.code A)) ≡ code (Graph.recTy {Γ = Γ} γ w A)
    code-agrees {Γ} {a} γ w A = sym (Point.decoded {Γ = Γ} γ w a (Codes.code A) (Codes.sorted A))
      ∙ cong (λ T → code (Graph.recTy {Γ = Γ} γ w T)) (Codes.decoded A)

    abstraction-agrees : ∀ {Γ a} (γ : N.Con) (w : fst (Graph.ConGraph Γ γ))
      (A : C.Ty Γ a) (t : C.Tm (C.ext Γ A))
      → ∥ Native.Beta (Raw.lam (code (Graph.recTy {Γ = Γ} γ w A))
            (body (Graph.recTm {Γ = C.ext Γ A}
              (N.ext γ (Graph.recTy {Γ = Γ} γ w A)) (Graph.extended {Γ = Γ} γ w A) t)))
          (body (Graph.recTm {Γ = Γ} γ w (Lambda.abstraction A t))) ∥₁
    abstraction-agrees {Γ} {a} γ w A t = PT.rec squash₁
      (λ literal → PT.map Native.beta-sym (Graph.literal-sound {Γ = Γ} γ w literal))
      (Lambda.literal A t)

  operations : Interface.Operations
  operations = record
    { Relation = λ Γ γ → fst (Graph.ConGraph Γ γ)
    ; type = λ {Γ} {a} γ w A → Graph.recTy {Γ = Γ} {r = a} γ w A
    ; term = λ {Γ} γ w t → Graph.recTm {Γ = Γ} γ w t
    ; chosen = Graph.totalCon
    ; extended = λ {Γ} {a} γ w A → Graph.extended {Γ = Γ} {a = a} γ w A
    ; universe = λ {Γ} γ w r → Graph.RepOps.universe-code {Γ = γ} r
    ; type-universe = λ {Γ} γ w r → Code.universe-code {Γ = γ} r
    ; type-code = λ {Γ} {a} γ w A → code-agrees {Γ = Γ} {a = a} γ w A
    ; product = λ {Γ} {a} {b} γ w A B → Code.Pi-code {Γ = γ}
        (Graph.recTy {Γ = Γ} γ w A)
        (Graph.recTy {Γ = C.ext Γ A} (N.ext γ (Graph.recTy {Γ = Γ} γ w A))
          (Graph.extended {Γ = Γ} γ w A) B)
    ; abstraction = λ {Γ} {a} γ w A t → abstraction-agrees {Γ = Γ} {a = a} γ w A t
    ; application = λ {Γ} γ w {f} {x} d → Point.application {Γ = Γ} γ w {f = f} {x = x} d
    ; newest = λ {Γ} {a} γ w A → Graph.fresh-body {Γ = Γ} {a = a} γ w A
    ; weakening = λ {Γ} {a} γ w A t → Graph.old-body {Γ = Γ} {a = a} γ w A t
    }

  scoped : Interface.Scoped operations Readout.readout
  scoped = record
    { environment = Readout.environment
    ; scope = Readout.scope
    ; subject = Readout.subject-fold
    }

  empty-image : Interface.Operations.Relation operations C.empty N.ε
  empty-image = refl
