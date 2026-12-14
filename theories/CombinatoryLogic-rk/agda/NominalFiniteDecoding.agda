{-# OPTIONS --cubical --safe --guardedness #-}
module NominalFiniteDecoding where

-- Ordinary target decoding of the finite P/I6/P3 computations. These laws
-- use actual typed application chains and original beta, with no source fold.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero)
open import NominalStructure using (body; code)
open import NativeTyping using (Beta; beta-trans; beta-sym)
open import NativeInversion using (beta-path)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT
import NativeConfluence as Confluence
import NativeAlgebra as Algebra
import NativeCatalogueAtoms as Atoms
import NativeCombinators as SK
import NativeCatalogueTelescope as Telescope
import BoundedReduction as R
import NominalModel as Interface
import NominalModelApplication as Application
import NominalTupleApplication as Tuples
import NominalModelCodes as Codes
import NominalTotalDecoder as Decoder
import NominalDecoderAgreement as Agreement

module Laws (model : Interface.Model) (decoder : Decoder.TotalDecoder model)
  (operation : Application.Application model) (laws : Codes.CodeLaws model) where
  module M = Interface.Model model
  module D = Decoder.TotalDecoder decoder
  module C = Tuples.Chains model operation
  module Code = Codes.CodeLaws laws
  module Decode = Agreement.Laws model laws

  args1 : {Γ : M.Con} → M.Tm Γ → Fin 1 → M.Tm Γ
  args1 A i = R.caseFin i A (λ ())
  args2 : {Γ : M.Con} → M.Tm Γ → M.Tm Γ → Fin 2 → M.Tm Γ
  args2 A B i = R.caseFin i A (args1 B)

  abstract
    decoded-code : {Γ : M.Con} (r : Nat) (t : M.Tm Γ)
      (p : M.tyOf t ≡ (zero , M.universe r)) → code (D.decode r t) ≡ body t
    decoded-code r t p = cong code (D.agrees r t p) ∙ Code.El-code r t p

    decode-beta : {Γ : M.Con} (r : Nat) (t : M.Tm Γ)
      (p : M.tyOf t ≡ (zero , M.universe r)) (T : M.Ty Γ r)
      → ∥ Beta (body t) (code T) ∥₁ → D.decode r t ≡ T
    decode-beta r t p T eq = D.agrees r t p ∙ Decode.decode-beta r t p T eq

    saturation : {Γ : M.Con} (d : Nat) (head out : M.Tm Γ) (xs : Fin d → M.Tm Γ)
      (literal expected : R.Raw Nat _)
      → ∥ Beta literal (body head) ∥₁ → C.Chain d head xs out
      → R.Steps (Telescope.run-tuple d literal (λ i → body (xs i))) expected
      → ∥ Beta (body out) expected ∥₁
    saturation d head out xs literal expected start chain computation = PT.rec2 squash₁
      (λ initial applied → ∣ beta-trans (beta-sym applied)
        (beta-trans (C.run-beta d (λ i → body (xs i)) (beta-sym initial))
          (Confluence.steps-beta computation)) ∣₁)
      start (C.chain-sound d head xs out chain)

    I6 : {Γ : M.Con} (a b : Nat) (head A out : M.Tm Γ)
      (pA : M.tyOf A ≡ (zero , M.universe a))
      (pOut : M.tyOf out ≡ (zero , M.universe (suc a)))
      → ∥ Beta (Atoms.I6 a b) (body head) ∥₁
      → C.Chain 1 head (args1 A) out
      → D.decode (suc a) out ≡ M.Pi (D.decode a A) (M.universe b)
    I6 {Γ} a b head A out pA pOut start chain = decode-beta (suc a) out pOut target
      (PT.map (λ eq → beta-trans eq (beta-path (sym target-code)))
        (saturation 1 head out (args1 A) (Atoms.I6 a b) (R.pi (body A) (R.U b))
          start chain (Atoms.I6-beta a b (body A))))
      where
      target : M.Ty Γ (suc a)
      target = M.Pi (D.decode a A) (M.universe b)
      target-code : code target ≡ R.pi (body A) (R.U b)
      target-code = Code.Pi-code (D.decode a A) (M.universe b)
        ∙ cong₂ R.pi (decoded-code a A pA) (Code.universe-code b)

    P3 : {Γ : M.Con} (a b c : Nat) (head A out : M.Tm Γ)
      (pA : M.tyOf A ≡ (zero , M.universe a))
      (pOut : M.tyOf out ≡ (zero , M.universe (suc (suc a))))
      → ∥ Beta (Atoms.P3 a b c) (body head) ∥₁
      → C.Chain 1 head (args1 A) out
      → D.decode (suc (suc a)) out ≡ M.Pi (M.Pi (D.decode a A) (M.universe b)) (M.universe c)
    P3 {Γ} a b c head A out pA pOut start chain = decode-beta (suc (suc a)) out pOut target
      (PT.map (λ eq → beta-trans eq (beta-path (sym target-code)))
        (saturation 1 head out (args1 A) (Atoms.P3 a b c) (R.pi (R.pi (body A) (R.U b)) (R.U c))
          start chain (Atoms.P3-beta a b c (body A))))
      where
      inner : M.Ty Γ (suc a)
      inner = M.Pi (D.decode a A) (M.universe b)
      target : M.Ty Γ (suc (suc a))
      target = M.Pi inner (M.universe c)
      inner-code : code inner ≡ R.pi (body A) (R.U b)
      inner-code = Code.Pi-code (D.decode a A) (M.universe b)
        ∙ cong₂ R.pi (decoded-code a A pA) (Code.universe-code b)
      target-code : code target ≡ R.pi (R.pi (body A) (R.U b)) (R.U c)
      target-code = Code.Pi-code inner (M.universe c) ∙ cong₂ R.pi inner-code (Code.universe-code c)

    P : {Γ : M.Con} (a b : Nat) (head A B out : M.Tm Γ)
      (pA : M.tyOf A ≡ (zero , M.universe a))
      (pOut : M.tyOf out ≡ (zero , M.universe (max (suc a) b)))
      (cod : M.Tm (M.ext Γ (D.decode a A)))
      (pCod : M.tyOf cod ≡ (zero , M.universe b))
      → ∥ Beta (SK.P a b) (body head) ∥₁ → C.Chain 2 head (args2 A B) out
      → ∥ Beta (body cod) (R.app (R.shift (body B)) (R.var fzero)) ∥₁
      → D.decode (max (suc a) b) out ≡ M.Pi (D.decode a A) (D.decode b cod)
    P {Γ} a b head A B out pA pOut cod pCod start chain opened = decode-beta (max (suc a) b) out pOut target
      (PT.rec2 squash₁ (λ value family → ∣ beta-trans value
        (beta-trans (Algebra.beta-pi (beta-path (sym (decoded-code a A pA)))
          (beta-trans (beta-sym family) (beta-path (sym (decoded-code b cod pCod)))))
          (beta-path (sym (Code.Pi-code (D.decode a A) (D.decode b cod))))) ∣₁)
        (saturation 2 head out (args2 A B) (SK.P a b)
          (R.pi (body A) (R.app (R.shift (body B)) (R.var fzero))) start chain (SK.P-beta a b (body A) (body B))) opened)
      where
      target : M.Ty Γ (max (suc a) b)
      target = M.Pi (D.decode a A) (D.decode b cod)
