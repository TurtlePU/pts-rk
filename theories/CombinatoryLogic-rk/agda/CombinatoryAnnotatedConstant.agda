{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryAnnotatedConstant where

-- The actual annotated K(3) program is realized and typed from independent
-- domain/codomain codes and a genuinely typed argument.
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
open import CombinatoryConstant using (K-reindexed-beta)
open import CombinatoryLogical using (universe-guard; decode-variable; weaken-pair)

module Constant {n : Nat} (Ω : A.CatalogueSource.Context n) (a b : Nat)
  (D E t : P.Code n) (D′ E′ t′ : C.Tm (A.CatalogueSource.world Ω))
  (rd : A.CatalogueSource.Realizes Ω D D′)
  (re : A.CatalogueSource.Realizes Ω E E′)
  (rt : A.CatalogueSource.Realizes Ω t t′)
  (pd : C.tyOf D′ ≡ (zero , C.U a))
  (pe : C.tyOf E′ ≡ (zero , C.U b))
  (pt : C.tyOf t′ ≡ (a , C.El a D′ pd)) where
  private
    Γ = A.CatalogueSource.world Ω
    module I = Inputs.Inputs Ω
    ΓD = C.ext C.empty (C.U a)
    ΓDE = C.ext ΓD (C.U b)
    A₁ : C.Ty ΓDE a
    A₁ = C.subTy (C.varEl a) (C.wk (C.U b))
    B₂ : C.Ty (C.ext ΓDE A₁) b
    B₂ = C.subTy (C.varEl b) (C.wk A₁)
    A₂ : C.Ty (C.ext ΓDE A₁) a
    A₂ = C.subTy A₁ (C.wk A₁)
    A₃ : C.Ty (C.ext (C.ext ΓDE A₁) B₂) a
    A₃ = C.subTy A₂ (C.wk B₂)
    pd′ = universe-guard a (C.eps {Γ = Γ}) D′ pd
    σD = C.pair C.eps D′ pd′
    pe′ = universe-guard b σD E′ pe
    σDE = C.pair σD E′ pe′
    domain-path : C.subTy A₁ σDE ≡ C.El a D′ pd
    domain-path = weaken-pair (C.varEl a) (C.U b) σD E′ pe′
      ∙ decode-variable a C.eps D′ pd′ pd
    pt′ : C.tyOf t′ ≡ (a , C.subTy A₁ σDE)
    pt′ = pt ∙ λ i → a , sym domain-path i
    σt = C.pair σDE t′ pt′
    inputs = I.snoc (I.snoc (I.snoc I.empty D D′ rd pd′) E E′ re pe′) t t′ rt pt′
    certificate = Prefix.realize-inputs Ω (P.original (B.K a b)) (fsuc (fsuc (fsuc fzero))) inputs
    package = Q.partial (P.classifier (P.original (B.K a b))) (fsuc (fsuc (fsuc fzero)))

  value : C.Tm (A.CatalogueSource.world Ω)
  value = C.Catalogue.runTuple (Q.telescope package) σt (C.subTm (C.K-atom a b) C.eps) (R.sequence certificate)
  realizes : A.CatalogueSource.Realizes Ω (Compiler.constant a b D E t) value
  realizes = R.realized certificate

  private
    B-at : C.subTy B₂ σt ≡ C.El b E′ pe
    B-at = weaken-pair (C.varEl b) A₁ σDE t′ pt′ ∙ decode-variable b σD E′ pe′ pe
    A₂-at : C.subTy A₂ σt ≡ C.El a D′ pd
    A₂-at = weaken-pair A₁ A₁ σDE t′ pt′ ∙ domain-path
    C₀ = C.subTy B₂ σt
    τ = C.comp σt (C.wk C₀)
    body-path : C.subTy A₃ (C.lift σt B₂) ≡ C.subTy (C.subTy A₂ σt) (C.wk C₀)
    body-path = weaken-pair A₂ B₂ τ (C.q C₀) (C.liftType σt B₂)
      ∙ sym (C.ty-comp A₂ σt (C.wk C₀))

  sorted : C.tyOf value ≡ (max (suc b) a ,
    C.Pi (C.El b E′ pe) (C.subTy (C.El a D′ pd) (C.wk (C.El b E′ pe))))
  sorted = R.sorted certificate
    ∙ (λ i → max (suc b) a , C.Pi-sub B₂ A₃ σt i)
    ∙ (λ i → max (suc b) a , C.Pi C₀ (body-path i))
    ∙ λ i → max (suc b) a , C.Pi (B-at i) (C.subTy (A₂-at i) (C.wk (B-at i)))

  private
    module Computation (ds : C.Catalogue.TupleSpine (Q.telescope package) σt
      (C.subTm (C.K-atom a b) (C.eps {Γ = Γ}))) where
      dD = fst ds
      dE = fst (snd ds)
      dt = fst (snd (snd ds))
      type-spine : C.Spine (C.subTm (C.K-atom a b) (C.eps {Γ = Γ})) 2
      type-spine = C.step (C.step C.done (C.sndS (C.fstS (C.fstS σt))) dD)
        (C.sndS (C.fstS σt)) dE
      input-path : C.sndS σt ≡ t′
      input-path = C.beta-snd-derived σDE t′ pt′
      computes : {Δ : C.Con} (τ : C.Sub Δ Γ) {x : C.Tm Δ}
        (e : C.Ap (C.subTm (C.Catalogue.runTuple (Q.telescope package) σt
          (C.subTm (C.K-atom a b) (C.eps {Γ = Γ})) ds) τ) x)
        → C.apTy e ≡ C.tyOf (C.subTm t′ τ) → C.runAp e ≡ C.subTm t′ τ
      computes {Δ} τ e he = join (C.Tm Δ) core term-path
        where
        join : (X : Set) {x y z : X} → x ≡ y → y ≡ z → x ≡ z
        join X p q = p ∙ q
        rev : (X : Set) {x y : X} → x ≡ y → y ≡ x
        rev X p = sym p
        term-path : C.subTm (C.sndS σt) τ ≡ C.subTm t′ τ
        term-path = cong (λ (t : C.Tm Γ) → C.subTm t τ) input-path
        type-path : C.tyOf (C.subTm (C.sndS σt) τ) ≡ C.tyOf (C.subTm t′ τ)
        type-path = cong (λ (t : C.Tm Δ) → C.tyOf t) term-path
        same-type : C.apTy e ≡ C.tyOf (C.subTm (C.sndS σt) τ)
        same-type = join (C.RankedTy Δ) he (rev (C.RankedTy Δ) type-path)
        core : C.runAp e ≡ C.subTm (C.sndS σt) τ
        core = K-reindexed-beta a b type-spine (C.sndS σt) dt τ e same-type


  computes : {Δ : C.Con} (τ : C.Sub Δ (A.CatalogueSource.world Ω)) {x : C.Tm Δ}
    (e : C.Ap (C.subTm value τ) x)
    → C.apTy e ≡ C.tyOf (C.subTm t′ τ) → C.runAp e ≡ C.subTm t′ τ
  computes = Computation.computes (R.sequence certificate)
