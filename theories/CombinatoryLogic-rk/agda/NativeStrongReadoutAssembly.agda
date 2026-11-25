{-# OPTIONS --cubical --safe --guardedness #-}
module NativeStrongReadoutAssembly where

-- Assemble the contextual readout before specializing the ordinary target.
-- The four scalar inputs are point laws, not represented-program soundness.
open import PTSPrelude
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
import StrongCombinatory as C
import StrongContextualGraphInterpretation as Fold
import CombinatoryNominalReadout as Finish
import CombinatoryScopedExtension as Extension
import CombinatoryRealizationRawSoundness as Sound
import AnnotatedCombinatorySource as Annotated
import NominalRepresentation as Meaning
import NormalizedNaturalModel as Context
import NominalStructure as Nominal
import NominalOperations as N
import NativeTyping as Native
import BoundedReduction as Raw
private module S = Annotated.CatalogueSource

record PointLaws (target : Fold.Target) : Set₁ where
  private module Graph = Fold.Interpret target
  field
    preserves : ∀ {Γ r} (γ : N.Con) (w : fst (Graph.ConGraph Γ γ))
      (t : C.Tm Γ) (A : C.Ty Γ r) → C.tyOf t ≡ (r , A)
      → N.tyOf (Graph.recTm {Γ = Γ} γ w t) ≡ (r , Graph.recTy {Γ = Γ} γ w A)
    decoded : ∀ {Γ} (γ : N.Con) (w : fst (Graph.ConGraph Γ γ)) (r : Nat)
      (t : C.Tm Γ) (p : C.tyOf t ≡ (zero , C.U r))
      → Nominal.code (Graph.recTy {Γ = Γ} γ w (C.El r t p))
        ≡ Nominal.body (Graph.recTm {Γ = Γ} γ w t)
    atom : ∀ {Γ} (γ : N.Con) (w : fst (Graph.ConGraph Γ γ)) (h : Annotated.CatalogueAtom)
      → ∥ Native.Beta (Meaning.expanded (S.atom h))
          (Nominal.body (Graph.recTm {Γ = Γ} γ w (C.subTm (Annotated.catalogue-closed h) C.eps))) ∥₁
    application : ∀ {Γ} (γ : N.Con) (w : fst (Graph.ConGraph Γ γ))
      {f x : C.Tm Γ} (d : C.Ap f x)
      → ∥ Native.Beta (Raw.app (Nominal.body (Graph.recTm {Γ = Γ} γ w f))
            (Nominal.body (Graph.recTm {Γ = Γ} γ w x)))
          (Nominal.body (Graph.recTm {Γ = Γ} γ w (C.runAp d))) ∥₁

module Assemble (target : Fold.Target) (laws : PointLaws target) where
  module Graph = Fold.Interpret target
  private module M = Graph.M
  private module Code = Graph.Codes
  open PointLaws laws

  module Assembled = Finish.Finish (λ Γ γ → fst (Graph.ConGraph Γ γ))
    (λ {Γ} {r} γ w A → Graph.recTy {Γ = Γ} {r = r} γ w A)
    (λ {Γ} γ w t → Graph.recTm {Γ = Γ} γ w t) refl
    (λ {Γ} {r} γ w A → Graph.extended {Γ = Γ} {a = r} γ w A)
    (λ {Γ} {r} γ w t A p → preserves {Γ = Γ} {r = r} γ w t A p) (λ {Γ} γ w r → Code.universe-code {Γ = γ} r) (λ {Γ} γ w r t p → decoded {Γ = Γ} γ w r t p)
    (λ {Γ} {a} {b} γ w A B → Code.Pi-code (Graph.recTy {Γ = Γ} γ w A)
      (Graph.recTy {Γ = C.ext Γ A} (M.ext γ (Graph.recTy {Γ = Γ} γ w A))
        (Graph.extended {Γ = Γ} γ w A) B))
    (λ {Γ} {r} γ w A → Graph.fresh-body {Γ = Γ} γ w A)
    (λ {Γ} {r} γ w A t → Graph.old-body {Γ = Γ} {a = r} γ w A t)
    (λ {Γ} γ w r → Graph.RepOps.universe-code {Γ = γ} r)
    (λ {Γ} γ w h → atom {Γ = Γ} γ w h)
    (λ {Γ} γ w {f} {x} d → application {Γ = Γ} γ w {f = f} {x = x} d)

  readout : Sound.Readout
  readout = Assembled.readout
  module RawSoundness = Sound.Interpret readout

  environment : ∀ {n} (Ω : S.Context n) → Graph.Env (S.world Ω)
  environment = Assembled.Scope.environment

  scope : ∀ {n} (Ω : S.Context n) → Context.length (N.rawCon (fst (environment Ω))) ≡ n
  scope = Assembled.Scope.scope

  subject-fold : ∀ {n} (Ω : S.Context n) (t : C.Tm (S.world Ω))
    → Sound.Readout.subject readout Ω t ≡ subst Native.Term (scope Ω)
        (Nominal.body (Graph.recTm (fst (environment Ω)) (snd (environment Ω)) t))
  subject-fold Ω t = refl

  module ContextPoint = Extension.Point (λ Γ γ → fst (Graph.ConGraph Γ γ))
    Graph.recTy Graph.recTm refl Graph.extended decoded

  context-extension : ∀ {n} (Ω : S.Context n) (r : Nat) (A : S.Code n)
    (v : C.Tm (S.world Ω)) (represented : S.Realizes Ω A v)
    (sorted : C.tyOf v ≡ (zero , C.U r))
    → Sound.Readout.context readout (S.extend Ω r A v represented sorted)
      ≡ Native.extend (Sound.Readout.context readout Ω) (Sound.Readout.subject readout Ω v)
  context-extension = ContextPoint.context-extension
