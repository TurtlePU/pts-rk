{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryEncodedApplication where

-- Represent an ordinary intrinsic application by constructing its domain and
-- family metadata from actual represented encodings, not from native typing.
open import PTSPrelude
import Cubical.HITs.PropositionalTruncation as Trunc
open Trunc using (∣_∣₁; squash₁)
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryTypeCodes as Types
import CombinatoryRepresentationExistence as Exists
import CombinatoryBracketCorrectness as Bracket
import CombinatoryAbstraction as Abstract
import CombinatoryLogical as Logical
import CombinatoryTransport as Transport
private module S = A.CatalogueSource

module Over {n : Nat} (Ω : S.Context n) (a b : Nat)
  (D : S.Code n) (D′ : C.Tm (S.world Ω)) (rd : S.Realizes Ω D D′)
  (pd : C.tyOf D′ ≡ (zero , C.U a)) where
  domain = C.El a D′ pd
  extended = S.extend Ω a D D′ rd pd
  private module Compile = Bracket.InContext Ω a D D′ rd pd

  application : {B : C.Ty (C.ext (S.world Ω) domain) b}
    (f x : C.Tm (S.world Ω))
    (pf : C.tyOf f ≡ (max (suc a) b , C.Pi domain B))
    (px : C.tyOf x ≡ (a , domain))
    → Exists.Encoded extended B → Exists.Coded Ω f → Exists.Coded Ω x
    → Exists.Coded Ω (C.app domain B f x pf px)
  application {B} f x pf px (Types.encoded body′ pb eb , coded) =
    Trunc.rec3 squash₁ make coded
    where
    make : Σ (S.Code (suc n)) (λ body → S.Realizes extended body body′)
      → Σ (S.Code n) (λ fc → S.Realizes Ω fc f)
      → Σ (S.Code n) (λ xc → S.Realizes Ω xc x)
      → Exists.Coded Ω (C.app domain B f x pf px)
    make (body , rb) (fc , rf) (xc , rx) =
      ∣ S.application a b D (Compile.program body) fc xc ,
        subst (S.Realizes Ω (S.application a b D (Compile.program body) fc xc))
          result-path (S.application-code a b rd re rf rx pd pe pf′ px) ∣₁
      where
      result = Compile.compile rb
      E = Compile.Result.value result
      re = Compile.Result.realizes result
      pe : C.tyOf E ≡ (suc a , C.Pi domain (C.U b))
      pe = Compile.Result.sorted result ∙ cong (Bracket.abstract-type domain) pb
      module Family = Abstract.Family a b D′ pd body′ pb E pe (Compile.Result.law result)
      codomain : Logical.productFamily a b (D′ , pd) (E , pe) ≡ B
      codomain = Family.decoded ∙ eb
      pf′ : C.tyOf f ≡ (max (suc a) b , C.Pi domain (Logical.productFamily a b (D′ , pd) (E , pe)))
      pf′ = pf ∙ λ i → max (suc a) b , C.Pi domain (sym codomain i)
      result-path : C.runAp (C.makeAp {f = f} {x = x} domain
          (Logical.productFamily a b (D′ , pd) (E , pe)) pf′ px)
        ≡ C.app domain B f x pf px
      result-path = Transport.runAp-cong
        (C.makeAp {f = f} {x = x} domain (Logical.productFamily a b (D′ , pd) (E , pe)) pf′ px)
        (C.makeAp {f = f} {x = x} domain B pf px) refl refl
        (Transport.annotation-path refl codomain)
