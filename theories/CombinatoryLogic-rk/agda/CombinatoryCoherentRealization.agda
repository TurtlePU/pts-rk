{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCoherentRealization where

-- Construct an actual strong-source value from the independent ORIGINAL
-- annotation certificates. Recursion is on the four-child code certificate;
-- all newly generated product programs use the already proved source compiler.
-- The only semantic parameter is the ordinary Readout. Finite-law reflection
-- is the explicitly held stronger source quotient, not a target hypothesis.
open import PTSPrelude
import StrongCombinatory as C
import AnnotatedCombinatorySource as Annotated
import CombinatoryRealizedAlgebra as R
import CombinatoryLogical as Logical
import CombinatoryCanonicalAtoms as Programs
import CombinatoryProductCorrectness as Product
import CombinatoryProductExpansion as Expansion
import CombinatorySourceRetyping as Retyping
import CombinatoryRealizationRawSoundness as Sound
import CombinatoryNativeAnnotations as Ann
import NativeTyping as Native
import BoundedReduction as Raw
private module S = Annotated.CatalogueSource

module Interpret (readout : Sound.Readout) where
  private module I = Sound.Readout readout
  private module Typed = Retyping.Interpret readout
  private module Meaning = Sound.Interpret readout

  module Application {n : Nat} (Ω : S.Context n) (a b : Nat)
    (D E f x : S.Code n) (d e v u : C.Tm (S.world Ω))
    (rd : S.Realizes Ω D d) (re : S.Realizes Ω E e)
    (rf : S.Realizes Ω f v) (rx : S.Realizes Ω x u)
    (hD : Native.Typ (I.context Ω) (Ann.expand D) (Raw.U a))
    (hE : Native.Typ (I.context Ω) (Ann.expand E) (Raw.pi (Ann.expand D) (Raw.U b)))
    (hf : Native.Typ (I.context Ω) (Ann.expand f) (Raw.pi (Ann.expand D) (Ann.opened E)))
    (hx : Native.Typ (I.context Ω) (Ann.expand x) (Ann.expand D)) where

    pd : C.tyOf d ≡ (zero , C.U a)
    pd = Typed.sorted rd hD
    domain : R.Type Ω a D
    domain = R.type d rd pd

    private module FamilyType = R.Product domain (R.universe {Ω = R.extend domain} b)
    private family-type-code = Programs.product (S.declaration Ω) a zero D (S.universe b)
    private
      family-native : Native.Typ (I.context Ω) (Ann.expand E) (Ann.expand family-type-code)
      family-native = Native.conversion hE (Meaning.type-original FamilyType.product)
        (Native.beta-sym (Expansion.product (S.declaration Ω) a zero D (S.universe b)))

    pe : C.tyOf e ≡ (suc a , C.Pi (C.El a d pd) (C.U b))
    pe = Typed.typed re FamilyType.product family-native
      ∙ (λ i → suc a , FamilyType.decoded i)
      ∙ (λ i → suc a , C.Pi (C.El a d pd) (C.El-univ b i))

    private module FunctionType = Product.Applied Ω a b D E d e rd re pd pe
    private function-type : R.Type Ω (max (suc a) b) FunctionType.code
    function-type = R.type FunctionType.value FunctionType.realizes FunctionType.sorted
    private
      function-native : Native.Typ (I.context Ω) (Ann.expand f) (Ann.expand FunctionType.code)
      function-native = Native.conversion hf (Meaning.type-original function-type)
        (Native.beta-sym (Expansion.applied a b D E))

    pf : C.tyOf v ≡ (max (suc a) b , C.Pi (C.El a d pd)
      (Logical.productFamily a b (d , pd) (e , pe)))
    pf = Typed.typed rf function-type function-native
      ∙ λ i → max (suc a) b , FunctionType.decoded i

    px : C.tyOf u ≡ (a , C.El a d pd)
    px = Typed.typed rx domain hx

    value : C.Tm (S.world Ω)
    value = C.runAp (C.makeAp {f = v} {x = u} (C.El a d pd)
      (Logical.productFamily a b (d , pd) (e , pe)) pf px)
    realizes : S.Realizes Ω (S.application a b D E f x) value
    realizes = S.application-code a b rd re rf rx pd pe pf px

  realize : ∀ {n} (Ω : S.Context n) {t : S.Code n}
    → Ann.Coherent (I.context Ω) t
    → Σ (C.Tm (S.world Ω)) (S.Realizes Ω t)
  realize Ω (Ann.universe i) = C.univ i , S.universe-code i
  realize Ω (Ann.atom h) = C.subTm (Annotated.catalogue-closed h) C.eps , S.atom-code h
  realize Ω (Ann.free i) = S.environment Ω i , S.variable-code i
  realize Ω (Ann.application {a} {b} {D} {E} {f} {x} cd ce cf cx hD hE hf hx)
    with realize Ω cd | realize Ω ce | realize Ω cf | realize Ω cx
  ... | d , rd | e , re | v , rf | u , rx = Output.value , Output.realizes
    where module Output = Application Ω a b D E f x d e v u rd re rf rx hD hE hf hx

  type : ∀ {n r} (Ω : S.Context n) {D : S.Code n}
    → Ann.Coherent (I.context Ω) D
    → Native.Typ (I.context Ω) (Ann.expand D) (Raw.U r) → R.Type Ω r D
  type Ω coherent sorted with realize Ω coherent
  ... | v , represented = Typed.type represented sorted

  term : ∀ {n r} {Ω : S.Context n} {D t : S.Code n}
    → (A : R.Type Ω r D) → Ann.Coherent (I.context Ω) t
    → Native.Typ (I.context Ω) (Ann.expand t) (Ann.expand D) → R.Term A t
  term {Ω = Ω} A coherent typed with realize Ω coherent
  ... | v , represented = Typed.term represented A typed
