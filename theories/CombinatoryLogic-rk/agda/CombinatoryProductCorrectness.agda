{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryProductCorrectness where

-- Exact source typing and decoding of the data-only product builder.
-- The family is compiled from its actual open realization, not supplied
-- by a quotation oracle or obtained by reversing native beta reduction.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import StrongCombinatory as C
import CatalogueBasis as B
import AnnotatedCombinatorySource as A
import CombinatoryPrefixReannotation as P
import CombinatoryTypedPackages as Q
import CombinatoryRealizedSpine as R
import CombinatoryTupleInputs as Inputs
import CombinatoryPrefixRealization as Prefix
import CombinatoryLogical as L
import CombinatoryAbstraction as Abstract
import CombinatoryBracketCorrectness as Bracket
import CombinatoryCanonicalAtoms as Programs
open import CombinatoryTransport using (retargetAp; runAp-cong)
private module S = A.CatalogueSource

module Applied {n : Nat} (Ω : S.Context n) (a b : Nat)
  (D E : S.Code n) (D′ E′ : C.Tm (S.world Ω))
  (rd : S.Realizes Ω D D′) (re : S.Realizes Ω E E′)
  (pd : C.tyOf D′ ≡ (zero , C.U a))
  (pe : C.tyOf E′ ≡ (suc a , C.Pi (C.El a D′ pd) (C.U b))) where
  private
    Γ = S.world Ω
    r = max (suc a) b
    module I = Inputs.Inputs Ω
    domain = C.El a D′ pd
    family : C.Ty (C.ext C.empty (C.U a)) (suc a)
    family = C.Pi (C.varEl a) (C.U b)
    pd′ = L.universe-guard a (C.eps {Γ = Γ}) D′ pd
    σD = C.pair C.eps D′ pd′
    family-at : C.subTy family σD ≡ C.Pi domain (C.U b)
    family-at = C.Pi-sub (C.varEl a) (C.U b) σD
      ∙ cong (C.Pi (C.subTy (C.varEl a) σD)) (C.U-sub b (C.lift σD (C.varEl a)))
      ∙ cong (λ X → C.Pi X (C.U b)) (L.decode-variable a C.eps D′ pd′ pd)
    pe′ : C.tyOf E′ ≡ (suc a , C.subTy family σD)
    pe′ = pe ∙ λ i → suc a , sym family-at i
    σE = C.pair σD E′ pe′
    inputs = I.snoc (I.snoc I.empty D D′ rd pd′) E E′ re pe′
    package = Q.partial (P.original-type (B.P a b)) (fsuc (fsuc fzero))
    abstract
      certificate : R.Realization Ω (P.original (B.P a b)) (I.codes inputs) package σE
      certificate = Prefix.realize-inputs Ω (P.original (B.P a b)) (fsuc (fsuc fzero)) inputs

  code : S.Code n
  code = P.annotated (P.original (B.P a b)) (P.snoc (P.snoc P.empty D) E)
  value : C.Tm (S.world Ω)
  value = C.Catalogue.runTuple (Q.telescope package) σE
    (C.subTm (C.P a b) (C.eps {Γ = Γ})) (R.sequence certificate)
  realizes : S.Realizes Ω code value
  realizes = R.realized certificate
  sorted : C.tyOf value ≡ (zero , C.U (max (suc a) b))
  sorted = R.sorted certificate ∙ λ i → zero , C.U-sub r σE i

  private
    module Computation (ds : C.Catalogue.TupleSpine (Q.telescope package) σE
      (C.subTm (C.P a b) (C.eps {Γ = Γ})))
      (pResult : C.tyOf (C.Catalogue.runTuple (Q.telescope package) σE
        (C.subTm (C.P a b) (C.eps {Γ = Γ})) ds) ≡ (zero , C.U r)) where
      dD = fst ds
      dE = fst (snd ds)
      D-path : C.sndS (C.fstS σE) ≡ D′
      D-path = cong C.sndS (C.beta-fst σD E′ pe′) ∙ C.beta-snd-derived C.eps D′ pd′
      E-path : C.sndS σE ≡ E′
      E-path = C.beta-snd-derived σD E′ pe′
      dD′ = retargetAp dD refl D-path
      f-path : C.runAp dD ≡ C.runAp dD′
      f-path = runAp-cong dD dD′ refl D-path refl
      dE′ = retargetAp dE f-path E-path
      result-path : C.runAp dE ≡ C.runAp dE′
      result-path = runAp-cong dE dE′ f-path E-path refl
      pResult′ : C.apTy dE′ ≡ (zero , C.U r)
      pResult′ = sym (cong C.tyOf result-path) ∙ pResult
      module Family = L.PInstance a b D′ E′ pd pe
      decoded : C.El r (C.Catalogue.runTuple (Q.telescope package) σE
        (C.subTm (C.P a b) (C.eps {Γ = Γ})) ds) pResult
        ≡ C.Pi domain (L.productFamily a b (D′ , pd) (E′ , pe))
      decoded = L.El-cong r result-path pResult pResult′
        ∙ C.beta-P a b D′ E′ dD′ dE′ pd Family.dBx Family.family-type pResult′

  decoded : C.El (max (suc a) b) value sorted
    ≡ C.Pi (C.El a D′ pd) (L.productFamily a b (D′ , pd) (E′ , pe))
  decoded = Computation.decoded (R.sequence certificate) sorted

module Product {n : Nat} (Ω : S.Context n) (a b : Nat)
  (D : S.Code n) (D′ : C.Tm (S.world Ω))
  (rd : S.Realizes Ω D D′) (pd : C.tyOf D′ ≡ (zero , C.U a))
  (body : S.Code (suc n)) (body′ : C.Tm (C.ext (S.world Ω) (C.El a D′ pd)))
  (rb : S.Realizes (S.extend Ω a D D′ rd pd) body body′)
  (pb : C.tyOf body′ ≡ (zero , C.U b)) where
  private
    module Compile = Bracket.InContext Ω a D D′ rd pd
    compiled = Compile.compile rb
    family-type : C.tyOf (Compile.Result.value compiled)
      ≡ (suc a , C.Pi (C.El a D′ pd) (C.U b))
    family-type = Compile.Result.sorted compiled ∙ cong (Bracket.abstract-type (C.El a D′ pd)) pb
    module Output = Applied Ω a b D (Compile.program body) D′ (Compile.Result.value compiled)
      rd (Compile.Result.realizes compiled) pd family-type
    module Family = Abstract.Family a b D′ pd body′ pb (Compile.Result.value compiled)
      family-type (Compile.Result.law compiled)

  value : C.Tm (S.world Ω)
  value = Output.value
  realizes : S.Realizes Ω (Programs.product (S.declaration Ω) a b D body) value
  realizes = Output.realizes
  sorted : C.tyOf value ≡ (zero , C.U (max (suc a) b))
  sorted = Output.sorted
  decoded : C.El (max (suc a) b) value sorted
    ≡ C.Pi (C.El a D′ pd) (C.El b body′ pb)
  decoded = Output.decoded ∙ cong (C.Pi (C.El a D′ pd)) Family.decoded
