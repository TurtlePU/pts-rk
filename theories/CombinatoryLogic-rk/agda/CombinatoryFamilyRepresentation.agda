{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryFamilyRepresentation where

-- A source representation lemma, not a quotation/abstraction assumption.
-- The domain and family are GIVEN source programs. The uniform law below
-- is ordinary decoding after reindexing and a genuine typed application;
-- finite stage instances must derive it from their existing decoding laws.
open import PTSPrelude
open import StrongCombinatory
import CombinatoryLogical as Logical
open import CombinatoryLogical using (productFamily)
open import CombinatoryPiAlong

module Represented {Γ Δ : Con} {a b : Nat}
  (A : Ty Δ a) (B : Ty (ext Δ A) b) (σ : Sub Γ Δ)
  (D E : Tm Γ)
  (pD : tyOf D ≡ (zero , U a))
  (domain-decoded : El a D pD ≡ subTy A σ)
  (pE-base : tyOf E ≡ (suc a , Pi (subTy A σ) (U b)))
  (decode-family : {Θ : Con} (τ : Sub Θ Γ) (x : Tm Θ)
    (px : tyOf x ≡ (a , subTy A (comp σ τ)))
    (d : Ap (subTm E τ) x) (pd : apTy d ≡ (zero , U b))
    → ElApp d b pd ≡ subTy B (pair (comp σ τ) x px)) where

  domain : Ty Γ a
  domain = El a D pD

  pE : tyOf E ≡ (suc a , Pi domain (U b))
  pE = pE-base ∙ λ i → suc a , Pi (sym domain-decoded i) (U b)

  private
    d : Ap (subTm E (wk domain)) (q domain)
    d = Logical.PInstance.dBx {Γ = Γ} a b D E pD pE
    pd : apTy d ≡ (zero , U b)
    pd = Logical.PInstance.family-type {Γ = Γ} a b D E pD pE
    px : tyOf (q domain) ≡ (a , subTy A (comp σ (wk domain)))
    px = lift-along-guard A σ domain (sym domain-decoded)

  family-path : productFamily a b (D , pD) (E , pE)
    ≡ subTy B (lift-along A σ domain (sym domain-decoded))
  family-path = decode-family (wk domain) (q domain) px d pd

  classifier-path : subTy (Pi A B) σ
    ≡ Pi domain (productFamily a b (D , pD) (E , pE))
  classifier-path = sym (Pi-along A B σ domain (sym domain-decoded))
    ∙ cong (Pi domain) (sym family-path)

  pF : (f : Tm Γ) → tyOf f ≡ (max (suc a) b , subTy (Pi A B) σ)
    → tyOf f ≡ (max (suc a) b , Pi domain (productFamily a b (D , pD) (E , pE)))
  pF f pf = pf ∙ λ i → max (suc a) b , classifier-path i

  -- The generated application retains the exact residual source type,
  -- independently of its chosen ordinary application certificate.
  application-result : (f x : Tm Γ)
    (pf : tyOf f ≡ (max (suc a) b , subTy (Pi A B) σ))
    (px : tyOf x ≡ (a , domain))
    → apTy (makeAp {f = f} {x = x} domain (productFamily a b (D , pD) (E , pE)) (pF f pf) px)
      ≡ (b , subTy B (pair σ x (argument-along A σ domain (sym domain-decoded) x px)))
  application-result f x pf px = λ i → b ,
    (cong (λ X → subTy X δ) family-path
      ∙ ty-comp B (lift-along A σ domain (sym domain-decoded)) δ
      ∙ cong (subTy B) (lift-along-single A σ domain (sym domain-decoded) x px)) i
    where
    δ = single domain x (Logical.argument-guard domain x px)
