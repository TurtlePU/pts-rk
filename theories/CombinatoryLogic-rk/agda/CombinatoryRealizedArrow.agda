{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRealizedArrow where

-- Exact source realization of the nondependent P/K arrow program used by
-- the Church input encoder. No native judgment or backwards beta is used.
open import PTSPrelude
import StrongCombinatory as C
import AnnotatedCombinatorySource as Annotated
import CombinatoryRealizedAlgebra as R
import CombinatoryAnnotatedBracket as Compiler
import CombinatoryPrefixReannotation as Prefix
import CatalogueBasis as Basis
import CombinatoryAbstraction as Abstraction
import CombinatoryProductCorrectness as Product
import CombinatoryBracketCorrectness as Bracket
import CombinatoryLogical as Logical
open import SCoherence using (wk-pair)
private module S = Annotated.CatalogueSource

-- Prove the algebra against an unknown realized family before specializing it
-- to the computed K prefix. This prevents elaboration from unfolding the
-- complete prefix certificate merely to compare two dependent endpoints.
module WithFamily {n a b : Nat} {Ω : S.Context n} {D E : S.Code n}
  (A : R.Type Ω a D) (B : R.Type Ω b E)
  (family-code : S.Code n) (family : C.Tm (S.world Ω))
  (family-realizes : S.Realizes Ω family-code family)
  (family-sorted : C.tyOf family ≡ (suc a , C.Pi (R.decode A) (C.U b)))
  (opened : Logical.productFamily a b
    (R.Type.value A , R.Type.sorted A) (family , family-sorted)
    ≡ C.subTy (R.decode B) (C.wk (R.decode A))) where
  private
    Γ = S.world Ω
    domain = R.decode A
    result = R.decode B
    body = Logical.productFamily a b
      (R.Type.value A , R.Type.sorted A) (family , family-sorted)
    module Applied = Product.Applied Ω a b D family-code
      (R.Type.value A) family (R.Type.realizes A) family-realizes
      (R.Type.sorted A) family-sorted

  abstract
    type : R.Type Ω (max (suc a) b) Applied.code
    type = R.type Applied.value Applied.realizes Applied.sorted
    family-decoded : R.decode type ≡ C.Pi domain body
    family-decoded = Applied.decoded
    decoded : R.decode type ≡ C.Pi domain (C.subTy result (C.wk domain))
    decoded = Applied.decoded ∙ cong (C.Pi domain) opened

  module Function {t : S.Code (suc n)} (value : C.Tm (C.ext Γ domain))
    (realized : S.Realizes (R.extend A) t value)
    (typed : C.tyOf value ≡ (b , C.subTy result (C.wk domain))) where
    private
      module Compile = Bracket.InContext Ω a D (R.Type.value A) (R.Type.realizes A) (R.Type.sorted A)
      compiled = Compile.compile realized
    abstract
      term : R.Term type (Compiler.compile-fixed (S.declaration Ω) a D t)
      term = R.term (Compile.Result.value compiled) (Compile.Result.realizes compiled)
        (Compile.Result.sorted compiled ∙ cong (Bracket.abstract-type domain) typed
          ∙ λ i → max (suc a) b , sym decoded i)

  module Apply {f x : S.Code n} (function : R.Term type f) (argument : R.Term A x) where
    private
      pf : C.tyOf (R.Term.value function) ≡ (max (suc a) b , C.Pi domain body)
      pf = R.Term.typed function ∙ λ i → max (suc a) b , family-decoded i
      operation : C.Ap (R.Term.value function) (R.Term.value argument)
      operation = C.makeAp domain body pf (R.Term.typed argument)
      σ = C.single domain (R.Term.value argument) (C.Ap.argumentType operation)
      result-path : C.subTy body σ ≡ result
      result-path = cong (λ T → C.subTy T σ) opened
        ∙ C.ty-comp result (C.wk domain) σ
        ∙ cong (C.subTy result) (wk-pair C.id (R.Term.value argument) (C.Ap.argumentType operation))
        ∙ C.ty-id result
    abstract
      term : R.Term B (S.application a b D family-code f x)
      term = R.term (C.runAp operation)
        (S.application-code a b (R.Type.realizes A) family-realizes
          (R.Term.realizes function) (R.Term.realizes argument)
          (R.Type.sorted A) family-sorted pf (R.Term.typed argument))
        (λ i → b , result-path i)

module Arrow {n a b : Nat} {Ω : S.Context n} {D E : S.Code n}
  (A : R.Type Ω a D) (B : R.Type Ω b E) where
  private
    Γ = S.world Ω
    domain = R.decode A
    result = R.decode B
    result-typed : C.tyOf (R.Type.value B) ≡ (zero , C.El zero (C.univ b) refl)
    result-typed = R.Type.sorted B ∙ λ i → zero , sym (C.El-univ b) i
    module Constant = Abstraction.Constant Ω zero a (S.universe b) D E
      (C.univ b) (R.Type.value A) (R.Type.value B)
      (S.universe-code b) (R.Type.realizes A) (R.Type.realizes B)
      refl (R.Type.sorted A) result-typed

  family-code : S.Code n
  family-code = Compiler.constant zero a (S.universe b) D E
  family : C.Tm Γ
  family = Constant.value
  family-realizes : S.Realizes Ω family-code family
  family-realizes = Constant.realizes
  family-sorted : C.tyOf family ≡ (suc a , C.Pi domain (C.U b))
  family-sorted = Constant.sorted
    ∙ (λ i → suc a , C.Pi domain (C.subTy (C.El-univ b i) (C.wk domain)))
    ∙ λ i → suc a , C.Pi domain (C.U-sub b (C.wk domain) i)

  private
    weakened-sorted : C.tyOf (C.subTm (R.Type.value B) (C.wk domain)) ≡ (zero , C.U b)
    weakened-sorted = C.El-sub-guard b (R.Type.value B) (R.Type.sorted B) (C.wk domain)
    module Family = Abstraction.Family a b (R.Type.value A) (R.Type.sorted A)
      (C.subTm (R.Type.value B) (C.wk domain)) weakened-sorted
      family family-sorted Constant.law

  opened : Logical.productFamily a b
    (R.Type.value A , R.Type.sorted A) (family , family-sorted)
    ≡ C.subTy result (C.wk domain)
  opened = Family.decoded ∙ sym
    (C.El-sub b (R.Type.value B) (R.Type.sorted B) (C.wk domain) weakened-sorted)

  open WithFamily A B family-code family family-realizes family-sorted opened public
