{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatorySubstitutionLaw where

-- A genuine dependent S distribution step composes the two recursively
-- proved abstraction laws, with all intermediate applications constructed
-- from their ordinary source function/argument types.
open import PTSPrelude
open import StrongCombinatory
import CombinatoryLogical as L
import CombinatoryAbstraction as Bracket
open import CombinatoryApplication using (mapAp; app-natural)
open import CombinatoryTransport using (retargetAp; runAp-cong)
open import CombinatorySBracket using (S-reindexed-beta)

module Distribution {Γ : Con} (a b c : Nat) (guards : Template.Guards a b c)
  (D : Ty Γ a) (E : Ty (ext Γ D) b) (F : Ty (ext (ext Γ D) E) c)
  (bodyf bodyg : Tm (ext Γ D))
  (pBodyf : tyOf bodyf ≡ (max (suc b) c , Pi E F))
  (pBodyg : tyOf bodyg ≡ (b , E))
  (f g : Tm Γ)
  (pf : tyOf f ≡ (max (suc a) (max (suc b) c) , Pi D (Pi E F)))
  (pg : tyOf g ≡ (max (suc a) b , Pi D E))
  (lawf : Bracket.Law D bodyf f) (lawg : Bracket.Law D bodyg g)
  (sp : Spine (subTm (S-guarded a b c guards) (eps {Γ = Γ})) 3)
  (df : Ap (run sp) f) (dg : Ap (runAp df) g) where
  body-application : Ap bodyf bodyg
  body-application = makeAp E F pBodyf pBodyg
  body = runAp body-application

  module Supplied {Δ : Con} (σ : Sub Δ Γ) (x : Tm Δ)
    (px : tyOf x ≡ (a , subTy D σ)) where
    δ = pair σ x px
    private
      pfσ = cong (λ T → subRanked T σ) pf
      pgσ = cong (λ T → subRanked T σ) pg
    fx : Ap (subTm f σ) x
    fx = L.instantiateAp σ D (Pi E F) (subTm f σ) x pfσ px
    gx : Ap (subTm g σ) x
    gx = L.instantiateAp σ D E (subTm g σ) x pgσ px
    fx-type : apTy fx ≡ tyOf (subTm bodyf δ)
    fx-type = L.instantiate-type σ D (Pi E F) (subTm f σ) x pfσ px
      ∙ sym (cong (λ T → subRanked T δ) pBodyf)
    gx-type : apTy gx ≡ tyOf (subTm bodyg δ)
    gx-type = L.instantiate-type σ D E (subTm g σ) x pgσ px
      ∙ sym (cong (λ T → subRanked T δ) pBodyg)
    fx-path : runAp fx ≡ subTm bodyf δ
    fx-path = lawf σ x px fx fx-type
    gx-path : runAp gx ≡ subTm bodyg δ
    gx-path = lawg σ x px gx gx-type
    private
      mapped = mapAp body-application δ
    fxgx : Ap (runAp fx) (runAp gx)
    fxgx = retargetAp mapped (sym fx-path) (sym gx-path)
    rhs-path : runAp fxgx ≡ subTm body δ
    rhs-path = sym (runAp-cong mapped fxgx (sym fx-path) (sym gx-path) refl)
      ∙ sym (app-natural body-application δ)
    rhs-type : apTy fxgx ≡ tyOf (subTm body δ)
    rhs-type = cong tyOf rhs-path

    computes : (d : Ap (subTm (runAp dg) σ) x)
      → apTy d ≡ tyOf (subTm body δ) → runAp d ≡ subTm body δ
    computes d pd = S-reindexed-beta a b c guards sp f g df dg σ x d fx gx fxgx
      (pd ∙ sym rhs-type) ∙ rhs-path

  law : Bracket.Law D body (runAp dg)
  law σ x px d pd = Supplied.computes σ x px d pd
