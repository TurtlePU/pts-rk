{-# OPTIONS --cubical --safe --guardedness #-}
module NominalContextEquality where
open import PTSPrelude
open import NominalStructure using (body; code)
open import NativeTyping using (Beta)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
import NominalOperations as N
import NormalizedInference as I
import NormalizedFamilies as F
import NormalizedNaturalModel as Native
import NominalModel as Interface
import NominalTotalDecoder as Decoder
import NominalModelCodes as Codes

abstract
  term-code : {Γ : N.Con} (t u : N.Tm Γ) → body t ≡ body u → t ≡ u
  term-code {Γ} t u e = cong (N.tm {Γ})
    (I.tm-path {Γ = Native.context (N.rawCon Γ)} {t = N.rawTm t} {u = N.rawTm u} e)

  term-beta : {Γ : N.Con} (t u : N.Tm Γ) → ∥ Beta (body t) (body u) ∥₁ → t ≡ u
  term-beta {Γ} t u e = term-code t u
    (F.normal-equal {t = body t} {u = body u}
      (I.body-normal (N.rawTm t)) (I.body-normal (N.rawTm u)) e)

module DecoderReflection (model : Interface.Model)
  (decoder : Decoder.TotalDecoder model) (laws : Codes.CodeLaws model) where
  module M = Interface.Model model
  module D = Decoder.TotalDecoder decoder
  module C = Codes.CodeLaws laws
  abstract
    reflects : {Γ : M.Con} (r : Nat) (t u : M.Tm Γ)
      (pt : M.tyOf {Γ} t ≡ (zero , M.universe {Γ} r))
      (pu : M.tyOf {Γ} u ≡ (zero , M.universe {Γ} r))
      → D.decode {Γ} r t ≡ D.decode {Γ} r u → t ≡ u
    reflects {Γ} r t u pt pu e = term-code t u
      (sym (C.El-code r t pt) ∙ cong code (sym (D.agrees r t pt))
       ∙ cong code e ∙ cong code (D.agrees r u pu) ∙ C.El-code r u pu)
