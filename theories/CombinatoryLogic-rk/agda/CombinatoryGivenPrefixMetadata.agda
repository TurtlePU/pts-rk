{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryGivenPrefixMetadata where

-- Reannotation metadata from arbitrary actual prefix spines and their
-- ordinary residual types. The decoder instances below are already derived
-- finite source laws; canonical Apps.construct certificates are not required.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import StrongCombinatory hiding (done; step)
import CatalogueBasis as B
import CatalogueStages as St
import CombinatoryPrefixMetadata as O
import CombinatoryPrefixFamily as OF
import CombinatorySchemeMetadata as S
import CombinatorySchemeFamily as SF
import CombinatoryFamilyRepresentation as R
import CombinatoryLogical as Logical
open import CombinatoryUniformFamily using (AppendedDecoder; module FamilyAfter)
open Catalogue using (Telescope; end; TupleSpine; runTuple)

DomainDecoder : ∀ {n a} {rs : St.Ranks n} (T : Telescope empty rs)
  → Ty (end T) a → Tm empty → Set
DomainDecoder {a = a} T A closed = {Γ : Con} (σ : Sub Γ (end T))
  (ds : TupleSpine T σ (subTm closed (eps {Γ = Γ})))
  (p : tyOf (runTuple T σ (subTm closed (eps {Γ = Γ})) ds) ≡ (zero , U a))
  → El a (runTuple T σ (subTm closed (eps {Γ = Γ})) ds) p ≡ subTy A σ

module GivenSpines {n a b : Nat} {rs : St.Ranks n}
  (T : Telescope empty rs) (A : Ty (end T) a) (B : Ty (ext (end T) A) b)
  (domain-head family-head head : Tm empty)
  (decode-domain : DomainDecoder T A domain-head)
  (decode-appended : AppendedDecoder T A B family-head)
  {Γ : Con} (σ : Sub Γ (end T))
  (dsD : TupleSpine T σ (subTm domain-head (eps {Γ = Γ})))
  (dsE : TupleSpine T σ (subTm family-head (eps {Γ = Γ})))
  (dsF : TupleSpine T σ (subTm head (eps {Γ = Γ})))
  (pD₀ : tyOf (runTuple T σ (subTm domain-head (eps {Γ = Γ})) dsD) ≡ (zero , subTy (U a) σ))
  (pE₀ : tyOf (runTuple T σ (subTm family-head (eps {Γ = Γ})) dsE) ≡ (suc a , subTy (Pi A (U b)) σ))
  (pF₀ : tyOf (runTuple T σ (subTm head (eps {Γ = Γ})) dsF) ≡ (max (suc a) b , subTy (Pi A B) σ)) where

  D : Tm Γ
  D = runTuple T σ (subTm domain-head (eps {Γ = Γ})) dsD
  E : Tm Γ
  E = runTuple T σ (subTm family-head (eps {Γ = Γ})) dsE
  f : Tm Γ
  f = runTuple T σ (subTm head (eps {Γ = Γ})) dsF

  pD : tyOf D ≡ (zero , U a)
  pD = pD₀ ∙ λ i → zero , U-sub a σ i
  domain-decoded : El a D pD ≡ subTy A σ
  domain-decoded = decode-domain σ dsD pD
  pE-base : tyOf E ≡ (suc a , Pi (subTy A σ) (U b))
  pE-base = pE₀ ∙ (λ i → suc a , Pi-sub A (U b) σ i)
    ∙ (λ i → suc a , Pi (subTy A σ) (U-sub b (lift σ A) i))

  module Uniform = FamilyAfter T A B family-head decode-appended {Γ} σ dsE
  module Represented = R.Represented {Γ = Γ} A B σ D E pD domain-decoded pE-base Uniform.decode-family
  open Represented public using (pE; family-path; classifier-path)

  pF : tyOf f ≡ (max (suc a) b , Pi (El a D pD)
    (Logical.productFamily a b (D , pD) (E , pE)))
  pF = Represented.pF f pF₀

  result-type = λ (x : Tm Γ) (px : tyOf x ≡ (a , El a D pD))
    → Represented.application-result f x pF₀ px

module Original {Γ : Con} (h : B.Atom) (j : Fin (St.arity h)) (head : Tm empty)
  (σ : Sub Γ (end (O.Domains h j))) = GivenSpines
    (O.Domains h j) (O.Domain h j) (O.Result h j)
    (O.domain-head h j) (O.family-head h j) head
    (O.decode-domain h j) (OF.decode-appended h j) {Γ} σ

module Scheme {Γ : Con} (h : B.Atom) (k : Fin (suc (St.arity h))) (ell : Nat)
  (j : Fin (St.index k)) (head : Tm empty) (σ : Sub Γ (end (S.Domains h k j))) = GivenSpines
    (S.Domains h k j) (S.Domain h k j) (S.Result h k ell j)
    (S.domain-head h k j) (S.family-head h k ell j) head
    (S.decode-domain h k j) (SF.decode-appended h k ell j) {Γ} σ
