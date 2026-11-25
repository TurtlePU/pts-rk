{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryAnnotatedIdentity where

open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import StrongCombinatory as C
import CatalogueBasis as B
import AnnotatedCombinatorySource as A
import CombinatoryAnnotatedBracket as Compiler
import CombinatoryPrefixReannotation as P
import CombinatoryTypedPackages as Q
import CombinatoryRealizedSpine as R
import CombinatoryTupleInputs as Inputs
import CombinatoryPrefixRealization as Prefix
open import CombinatoryLogical using (universe-guard; decode-variable; weaken-pair)
open import CombinatoryTransport using (mapSpine-along; retargetAp; runAp-cong)

abstract
  identity-reindexed-beta : {Γ Δ : C.Con} (a : Nat)
    (sp : C.Spine (C.subTm (C.I1 a) (C.eps {Γ = Γ})) 1)
    (τ : C.Sub Δ Γ) {x : C.Tm Δ} (d : C.Ap (C.subTm (C.run sp) τ) x)
    → C.apTy d ≡ C.tyOf x → C.runAp d ≡ x
  identity-reindexed-beta a sp τ {x} d pd with mapSpine-along sp τ
    (C.tm-comp (C.I1 a) C.eps τ ∙ cong (C.subTm (C.I1 a)) (C.eta-empty (C.comp C.eps τ)))
  ... | sp′ , p = ep ∙ C.beta-I1 a sp′ x d′ (sym (cong C.tyOf ep) ∙ pd)
    where
    d′ : C.Ap (C.run sp′) x
    d′ = retargetAp d p refl
    ep : C.runAp d ≡ C.runAp d′
    ep = runAp-cong d d′ p refl refl

module Identity {n : Nat} (Ω : A.CatalogueSource.Context n) (a : Nat)
  (D : P.Code n) (D′ : C.Tm (A.CatalogueSource.world Ω))
  (rd : A.CatalogueSource.Realizes Ω D D′)
  (pd : C.tyOf D′ ≡ (zero , C.U a)) where
  private
    Γ = A.CatalogueSource.world Ω
    module I = Inputs.Inputs Ω
    E = C.varEl {Γ = C.empty} a
    F = C.subTy E (C.wk E)
    pd′ = universe-guard a (C.eps {Γ = Γ}) D′ pd
    σD = C.pair C.eps D′ pd′
    inputs = I.snoc I.empty D D′ rd pd′
    certificate = Prefix.realize-inputs Ω (P.original (B.I1 a)) (fsuc fzero) inputs
    package = Q.partial (P.classifier (P.original (B.I1 a))) (fsuc fzero)
    domain-path : C.subTy E σD ≡ C.El a D′ pd
    domain-path = decode-variable a C.eps D′ pd′ pd
    E′ = C.subTy E σD
    body-path : C.subTy F (C.lift σD E) ≡ C.subTy E′ (C.wk E′)
    body-path = weaken-pair E E (C.comp σD (C.wk E′)) (C.q E′) (C.liftType σD E)
      ∙ sym (C.ty-comp E σD (C.wk E′))

  value : C.Tm (A.CatalogueSource.world Ω)
  value = C.Catalogue.runTuple (Q.telescope package) σD
    (C.subTm (C.I1 a) (C.eps {Γ = Γ})) (R.sequence certificate)
  realizes : A.CatalogueSource.Realizes Ω (Compiler.identity a D) value
  realizes = R.realized certificate
  sorted : C.tyOf value ≡ (max (suc a) a ,
    C.Pi (C.El a D′ pd) (C.subTy (C.El a D′ pd) (C.wk (C.El a D′ pd))))
  sorted = R.sorted certificate
    ∙ (λ i → max (suc a) a , C.Pi-sub E F σD i)
    ∙ (λ i → max (suc a) a , C.Pi E′ (body-path i))
    ∙ λ i → max (suc a) a , C.Pi (domain-path i) (C.subTy (domain-path i) (C.wk (domain-path i)))

  private
    module Computation (ds : C.Catalogue.TupleSpine (Q.telescope package) σD
      (C.subTm (C.I1 a) (C.eps {Γ = Γ}))) where
      computes : {Δ : C.Con} (τ : C.Sub Δ Γ) {x : C.Tm Δ}
        (d : C.Ap (C.subTm (C.Catalogue.runTuple (Q.telescope package) σD
          (C.subTm (C.I1 a) (C.eps {Γ = Γ})) ds) τ) x)
        → C.apTy d ≡ C.tyOf x → C.runAp d ≡ x
      computes τ d pd = identity-reindexed-beta a (C.step C.done (C.sndS σD) (fst ds)) τ d pd

  computes : {Δ : C.Con} (τ : C.Sub Δ (A.CatalogueSource.world Ω)) {x : C.Tm Δ}
    (d : C.Ap (C.subTm value τ) x) → C.apTy d ≡ C.tyOf x → C.runAp d ≡ x
  computes = Computation.computes (R.sequence certificate)
