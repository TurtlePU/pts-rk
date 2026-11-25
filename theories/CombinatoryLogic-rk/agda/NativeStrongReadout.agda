{-# OPTIONS --cubical --safe --guardedness #-}
module NativeStrongReadout where

-- Concrete instance of the accepted full quotient interpretation.
-- Its fields use the actual fold proofs, never raw typing premises.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
import Cubical.HITs.PropositionalTruncation as PT
import StrongCombinatory as C
import StrongContextualGraphInterpretation as Fold
import NativeFullGraphInputs as Inputs
import NativeStrongReadoutAssembly as Assembly
import CombinatoryNominalReadout as Finish
import CombinatoryScopedExtension as Extension
import CombinatoryStrongRepresentation as Representation
import CombinatoryRealizationRawSoundness as Sound
import AnnotatedCombinatorySource as Annotated
import NominalRepresentation as Meaning
import NominalReindexingCodes as Reindexing
import NormalizedSubstitution as Substitution
import NormalizedNaturalModel
import NominalStructure as Nominal
import NominalOperations as N
import NominalModelCodes as Codes
import NominalTotalDecoder as Decoder
import NominalTotalApplication as Application
import NativeTyping as Native
import NativeInversion as Inversion
import BoundedReduction as Raw
private module S = Annotated.CatalogueSource

target : Fold.Target
target = Fold.inputs Inputs.base Inputs.decoder Inputs.application Inputs.action
  Inputs.projection-images Inputs.atoms Inputs.classifiers Inputs.constants Inputs.codes
  Inputs.soriginal Inputs.stageOriginal Inputs.stage-code Inputs.s-code
module Graph = Fold.Interpret target
module M = Graph.M
module D = Decoder.TotalDecoder Inputs.decoder
module Ap = Application.TotalApplication Inputs.application
module Code = Codes.CodeLaws Inputs.codes

preserves : ∀ {Γ r} (γ : N.Con) (w : fst (Graph.ConGraph Γ γ))
  (t : C.Tm Γ) (A : C.Ty Γ r) → C.tyOf t ≡ (r , A)
  → N.tyOf (Graph.recTm γ w t) ≡ (r , Graph.recTy γ w A)
preserves {r = r} γ w t A p = Graph.argument-guard γ w A t
  (p ∙ cong (λ T → r , T) (sym (C.ty-id A)))
  ∙ cong (λ T → r , T) (M.ty-id (Graph.recTy γ w A))

decoded : ∀ {Γ} (γ : N.Con) (w : fst (Graph.ConGraph Γ γ)) (r : Nat)
  (t : C.Tm Γ) (p : C.tyOf t ≡ (zero , C.U r))
  → Nominal.code (Graph.recTy γ w (C.El r t p)) ≡ Nominal.body (Graph.recTm γ w t)
decoded γ w r t p = cong Nominal.code
  (D.agrees r (Graph.recTm γ w t) (Graph.graph-guard γ w r t p))
  ∙ Code.El-code r (Graph.recTm γ w t) (Graph.graph-guard γ w r t p)

atom : ∀ {Γ} (γ : N.Con) (w : fst (Graph.ConGraph Γ γ)) (h : Annotated.CatalogueAtom)
  → ∥ Native.Beta (Meaning.expanded (S.atom h))
      (Nominal.body (Graph.recTm {Γ = Γ} γ w (C.subTm (Annotated.catalogue-closed h) C.eps))) ∥₁
atom {Γ} γ w h = PT.map (λ e → Native.beta-trans
  (Inversion.beta-path (Meaning.atom-replace {m = zero} {n = NormalizedNaturalModel.length (N.rawCon γ)} (λ ()) h))
  (Native.beta-trans e (Inversion.beta-path head-path)))
  (Graph.atom-representation {n = zero} {Γ = Γ} γ w (λ ()) h (Representation.guard h))
  where
  head-path : Nominal.body (Graph.recTm {Γ = Γ} γ w (C.subTm (C.atomTerm h (Representation.guard h)) C.eps))
    ≡ Nominal.body (Graph.recTm {Γ = Γ} γ w (C.subTm (Annotated.catalogue-closed h) C.eps))
  head-path = cong (λ t → Nominal.body (Graph.recTm {Γ = Γ} γ w (C.subTm t C.eps)))
    (Representation.head h)

application : ∀ {Γ} (γ : N.Con) (w : fst (Graph.ConGraph Γ γ))
  {f x : C.Tm Γ} (d : C.Ap f x)
  → ∥ Native.Beta (Raw.app (Nominal.body (Graph.recTm γ w f)) (Nominal.body (Graph.recTm γ w x)))
      (Nominal.body (Graph.recTm γ w (C.runAp d))) ∥₁
application γ w {f} {x} d = Ap.apply-sound
  (Graph.recTy γ w (C.Ap.domain d))
  (Graph.recTy (M.ext γ (Graph.recTy γ w (C.Ap.domain d)))
    (Graph.extended γ w (C.Ap.domain d)) (C.Ap.codomain d))
  (Graph.recTm γ w f) (Graph.recTm γ w x)
  (preserves γ w f (C.Pi (C.Ap.domain d) (C.Ap.codomain d)) (C.Ap.functionType d))
  (Graph.argument-guard γ w (C.Ap.domain d) x (C.Ap.argumentType d))

laws : Assembly.PointLaws target
laws = record
  { preserves = λ {Γ} {r} γ w t A p → preserves {Γ = Γ} {r = r} γ w t A p
  ; decoded = λ {Γ} γ w r t p → decoded {Γ = Γ} γ w r t p
  ; atom = λ {Γ} γ w h → atom {Γ = Γ} γ w h
  ; application = λ {Γ} γ w {f} {x} d → application {Γ = Γ} γ w {f = f} {x = x} d
  }
module Assembled = Assembly.Assemble target laws
open Assembled public using (readout; environment; scope; subject-fold; context-extension)
module RawSoundness = Assembled.RawSoundness
