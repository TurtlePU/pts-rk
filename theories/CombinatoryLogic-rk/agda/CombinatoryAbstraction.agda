{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryAbstraction where

-- A substitution-uniform source beta law for an abstraction. Its concrete
-- K/I instances below use the checked annotated programs; application uses
-- the four structural induction hypotheses with this same contract.
open import PTSPrelude
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryPrefixReannotation as P
import CombinatoryLogical as Logical
import CombinatoryAnnotatedConstant as K
import CombinatoryAnnotatedIdentity as I
open import CombinatoryApplication using (q-pair)
open import SCoherence using (wk-pair)

Law : ∀ {Γ a} (D : C.Ty Γ a) → C.Tm (C.ext Γ D) → C.Tm Γ → Set
Law {Γ} {a} D body f = {Δ : C.Con} (σ : C.Sub Δ Γ) (x : C.Tm Δ)
  (px : C.tyOf x ≡ (a , C.subTy D σ))
  (d : C.Ap (C.subTm f σ) x)
  → C.apTy d ≡ C.tyOf (C.subTm body (C.pair σ x px))
  → C.runAp d ≡ C.subTm body (C.pair σ x px)

private
  join : (X : Set) {x y z : X} → x ≡ y → y ≡ z → x ≡ z
  join X p q = p ∙ q
  rev : (X : Set) {x y : X} → x ≡ y → y ≡ x
  rev X p = sym p

-- If the represented family computes to the open body, its actual source
-- productFamily decodes that body. This is the family-alignment step needed
-- by dependent S; no extensionality or native equality is used.
module Family {Γ : C.Con} (a b : Nat) (D : C.Tm Γ)
  (pD : C.tyOf D ≡ (zero , C.U a))
  (body : C.Tm (C.ext Γ (C.El a D pD))) (pBody : C.tyOf body ≡ (zero , C.U b))
  (f : C.Tm Γ) (pf : C.tyOf f ≡ (suc a , C.Pi (C.El a D pD) (C.U b)))
  (law : Law (C.El a D pD) body f) where
  private
    domain = C.El a D pD
    Ω = C.ext Γ domain
    δ : C.Sub Ω Ω
    δ = C.pair (C.wk domain) (C.q domain) refl
    body-path : C.subTm body δ ≡ body
    body-path = cong (C.subTm body) (C.eta-pair C.id) ∙ C.tm-id body
    body-type : C.tyOf (C.subTm body δ) ≡ (zero , C.U b)
    body-type = cong C.tyOf body-path ∙ pBody
    d : C.Ap (C.subTm f (C.wk domain)) (C.q domain)
    d = Logical.PInstance.dBx a b D f pD pf
    pd : C.apTy d ≡ (zero , C.U b)
    pd = Logical.PInstance.family-type a b D f pD pf
    applied : C.runAp d ≡ body
    applied = join (C.Tm Ω)
      (law (C.wk domain) (C.q domain) refl d
        (join (C.RankedTy Ω) pd (rev (C.RankedTy Ω) body-type))) body-path

  decoded : Logical.productFamily a b (D , pD) (f , pf) ≡ C.El b body pBody
  decoded = Logical.El-cong b applied pd pBody

module Constant {n : Nat} (Ω : A.CatalogueSource.Context n) (a b : Nat)
  (D E t : P.Code n) (D′ E′ t′ : C.Tm (A.CatalogueSource.world Ω))
  (rd : A.CatalogueSource.Realizes Ω D D′)
  (re : A.CatalogueSource.Realizes Ω E E′)
  (rt : A.CatalogueSource.Realizes Ω t t′)
  (pd : C.tyOf D′ ≡ (zero , C.U a))
  (pe : C.tyOf E′ ≡ (zero , C.U b))
  (pt : C.tyOf t′ ≡ (a , C.El a D′ pd)) where
  module Compiled = K.Constant Ω a b D E t D′ E′ t′ rd re rt pd pe pt
  open Compiled public using (value; realizes; sorted)

  law : Law (C.El b E′ pe) (C.subTm t′ (C.wk (C.El b E′ pe))) value
  law {Δ} σ x px d p = join (C.Tm Δ) (Compiled.computes σ d type-path) (rev (C.Tm Δ) term-path)
    where
    term-path : C.subTm (C.subTm t′ (C.wk (C.El b E′ pe))) (C.pair σ x px) ≡ C.subTm t′ σ
    term-path = C.tm-comp t′ (C.wk (C.El b E′ pe)) (C.pair σ x px)
      ∙ cong (C.subTm t′) (wk-pair σ x px)
    type-path : C.apTy d ≡ C.tyOf (C.subTm t′ σ)
    type-path = join (C.RankedTy Δ) p (cong C.tyOf term-path)

module Identity {n : Nat} (Ω : A.CatalogueSource.Context n) (a : Nat)
  (D : P.Code n) (D′ : C.Tm (A.CatalogueSource.world Ω))
  (rd : A.CatalogueSource.Realizes Ω D D′)
  (pd : C.tyOf D′ ≡ (zero , C.U a)) where
  module Compiled = I.Identity Ω a D D′ rd pd
  open Compiled public using (value; realizes; sorted)

  law : Law (C.El a D′ pd) (C.q (C.El a D′ pd)) value
  law {Δ} σ x px d p = join (C.Tm Δ)
    (Compiled.computes σ d (join (C.RankedTy Δ) p (cong C.tyOf (q-pair σ x px))))
    (rev (C.Tm Δ) (q-pair σ x px))
