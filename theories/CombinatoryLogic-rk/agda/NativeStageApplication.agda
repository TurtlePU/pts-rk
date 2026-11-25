{-# OPTIONS --cubical --safe --guardedness #-}
module NativeStageApplication where
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import NativeTyping using (Beta)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
open import NominalStructure using (body)
import NominalStructure
import NominalOperations as N
import NativeNominalModel as Model
import NativeNominalApplication as App
import NativeReindexingCodes as Action
import NominalReindexingCodes as Reindexing
import NominalTupleApplication
import NativeNominalStages as A
import NativeCatalogueTelescope as T
import CatalogueStages as St
import CatalogueBasis as B
import NormalizedSubstitution as Sub

open NominalStructure.Structure Model.native
open NominalTupleApplication.Chains Model.native App.native
open Reindexing.Reindexing Action.native

abstract
  full-tuple : {Γ Δ : Con} (h : B.Atom) (e : Fin (suc (St.arity h))) (σ : N.Sub Γ Δ)
    (xs : Fin (St.index e) → N.Tm Γ) (out : N.Tm Γ)
    → Chain (St.index e) (subTm (A.stage Δ (St.full h e)) σ) xs out
    → ∥ Beta (body out) (T.remaining (T.fixed h) e (Sub.sub-images (N.rawSub σ)) (λ i → body (xs i))) ∥₁
  full-tuple {Δ = Δ} h e σ xs out chain = exposed-tuple (T.fixed h) e (Sub.sub-images (N.rawSub σ))
    (subTm (A.stage Δ (St.full h e)) σ) xs out (term-sound (A.stage Δ (St.full h e)) σ) chain

  sort-tuple : {Γ Δ : Con} (h : B.Atom) (k : Fin (suc (St.arity h)))
    (e : Fin (suc (St.index k))) (d : Nat) (σ : N.Sub Γ Δ)
    (xs : Fin (St.index e) → N.Tm Γ) (out : N.Tm Γ)
    → Chain (St.index e) (subTm (A.stage Δ (St.sort-tail h k e d)) σ) xs out
    → ∥ Beta (body out) (T.remaining (T.cut (T.fixed h) k d) e (Sub.sub-images (N.rawSub σ)) (λ i → body (xs i))) ∥₁
  sort-tuple {Δ = Δ} h k e d σ xs out chain = exposed-tuple (T.cut (T.fixed h) k d) e (Sub.sub-images (N.rawSub σ))
    (subTm (A.stage Δ (St.sort-tail h k e d)) σ) xs out (term-sound (A.stage Δ (St.sort-tail h k e d)) σ) chain

  domain-tuple : {Γ Δ : Con} (h : B.Atom) (j : Fin (St.arity h))
    (e : Fin (suc (St.index j))) (σ : N.Sub Γ Δ)
    (xs : Fin (St.index e) → N.Tm Γ) (out : N.Tm Γ)
    → Chain (St.index e) (subTm (A.stage Δ (St.domain-prefix h j e)) σ) xs out
    → ∥ Beta (body out) (T.remaining (T.domain-telescope (T.fixed h) j) e (Sub.sub-images (N.rawSub σ)) (λ i → body (xs i))) ∥₁
  domain-tuple {Δ = Δ} h j e σ xs out chain = exposed-tuple (T.domain-telescope (T.fixed h) j) e (Sub.sub-images (N.rawSub σ))
    (subTm (A.stage Δ (St.domain-prefix h j e)) σ) xs out (term-sound (A.stage Δ (St.domain-prefix h j e)) σ) chain
