{-# OPTIONS --cubical --safe --guardedness #-}
module NominalFamilyReadout where

-- Ordinary native readout of a universe-valued family opened at the fresh
-- variable. This calculation has no source syntax or interpreter premise.
open import PTSPrelude
open import FiniteSyntax using (fzero)
open import NominalModel using (Model)
open import NominalStructure
open import NominalModelCodes using (CodeLaws; ranked-code-injective)
import NominalModelCodes as Codes
open import NominalModelApplication using (Application)
import NominalModelApplication as App
import NominalOperations as N
import NativeTyping as Native
import NativeAlgebra as Algebra
open import NativeInversion using (beta-path)
import BoundedReduction as Raw
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
import Cubical.HITs.PropositionalTruncation as PT

module Family (model : Model) (codes : CodeLaws model) (op : Application model)
  (Γ : N.Con) (a b : Nat) (D E : N.Tm Γ)
  (pD : Model.tyOf model D ≡ (zero , Model.universe model a))
  (pE : Model.tyOf model E ≡ (suc a , Model.Pi model (Model.El model a D pD) (Model.universe model b))) where
  open Structure model
  open Codes.Laws model codes
  open App.Laws model op

  domain : Ty Γ a
  domain = El a D pD
  extended : Con
  extended = ext Γ domain
  lifted : Ty extended a
  lifted = subTy domain (wk domain)
  weakened : Tm extended
  weakened = subTm E (wk domain)
  argument : Tm extended
  argument = q domain

  abstract
    domain-code : code domain ≡ body D
    domain-code = El-code a D pD
    universe-family-code : code (Pi domain (universe b)) ≡ Raw.pi (body D) (Raw.U b)
    universe-family-code = Pi-code domain (universe b) ∙ cong₂ Raw.pi domain-code (universe-code b)
    weakened-typed : tyOf weakened ≡ (suc a , Pi lifted (universe b))
    weakened-typed = ranked-code-injective (tyOf weakened) (suc a , Pi lifted (universe b))
      (weaken-type-code domain E
        ∙ cong Raw.shift (cong (λ T → code (snd T)) pE)
        ∙ cong Raw.shift (Pi-code domain (universe b) ∙ cong₂ Raw.pi refl (universe-code b))
        ∙ sym (Pi-code lifted (universe b)
          ∙ cong₂ Raw.pi (weaken-code domain domain) (universe-code b)))

  opened : Tm extended
  opened = apply lifted (universe b) weakened argument weakened-typed (qGuard domain)
  opened-typed : tyOf opened ≡ (zero , universe b)
  opened-typed = universe-type lifted b weakened argument weakened-typed (qGuard domain)
  family : Ty extended b
  family = El b opened opened-typed

  abstract
    opened-sound : ∥ Native.Beta (Raw.app (Raw.shift (body E)) (Raw.var fzero)) (body opened) ∥₁
    opened-sound = PT.map (λ e → Native.beta-trans
      (beta-path (sym (cong₂ Raw.app (weaken-body domain E) (q-code domain)))) e)
      (apply-sound lifted (universe b) weakened argument weakened-typed (qGuard domain))
    product-sound : ∥ Native.Beta (Raw.pi (body D) (Raw.app (Raw.shift (body E)) (Raw.var fzero)))
      (code (Pi domain family)) ∥₁
    product-sound = PT.map (λ e → Native.beta-trans (Algebra.beta-pi Native.beta-refl e)
      (beta-path (sym (Pi-code domain family
        ∙ cong₂ Raw.pi domain-code (El-code b opened opened-typed))))) opened-sound
