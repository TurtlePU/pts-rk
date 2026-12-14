{-# OPTIONS --cubical --safe --guardedness #-}
module NominalContextDecoderGraph where

-- Graph transport for the ordinary proof-independent total decoder.
-- The source fold imports these once; no source syntax occurs in the laws.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (isProp→PathP)
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
import DisplayedImages as Image
import NominalModel as Interface
import NominalTotalDecoder as Decoder
import NominalContextualApplication as Existing

module Laws (model : Interface.Model) (decoder : Decoder.TotalDecoder model) where
  module M = Interface.Model model
  module D = Decoder.TotalDecoder decoder
  module Decoded = Decoder.Adapt model decoder
  module Base = Existing.ModelInterpret model

  abstract
    decode-sub-image : {γ δ : M.Con} (r : Nat) (t : M.Tm δ)
      (p : M.tyOf {δ} t ≡ (zero , M.universe {δ} r)) (σ : M.Sub γ δ)
      (q : M.tyOf {γ} (M.subTm {γ} {δ} t σ) ≡ (zero , M.universe {γ} r)) (T : M.Ty γ r)
      → Image.Image (Image.Singleton M.ty-isSet (D.decode {δ} r t)) (λ U → M.subTy {γ} {δ} U σ) T
        ≡ Image.Singleton M.ty-isSet (D.decode {γ} r (M.subTm {γ} {δ} t σ)) T
    decode-sub-image {γ} {δ} r t p σ q T =
      Image.image-singleton M.ty-isSet M.ty-isSet (λ U → M.subTy {γ} {δ} U σ) (D.decode {δ} r t) T
      ∙ cong (λ U → Image.Singleton M.ty-isSet U T) (Decoded.decoded-sub {γ} {δ} σ r t p q)

    decode-sub-total : {γ δ : M.Con} (r : Nat) (t : M.Tm δ)
      (p : M.tyOf {δ} t ≡ (zero , M.universe {δ} r)) (σ : M.Sub γ δ)
      (q : M.tyOf {γ} (M.subTm {γ} {δ} t σ) ≡ (zero , M.universe {γ} r))
      → PathP (λ i → Σ (M.Ty γ r) (λ T → fst (decode-sub-image r t p σ q T i)))
          (M.subTy {γ} {δ} (D.decode {δ} r t) σ , ∣ D.decode {δ} r t , refl , refl ∣₁)
          (D.decode {γ} r (M.subTm {γ} {δ} t σ) , refl)
    decode-sub-total {γ} {δ} r t p σ q i =
      let
        value : M.subTy {γ} {δ} (D.decode {δ} r t) σ ≡ D.decode {γ} r (M.subTm {γ} {δ} t σ)
        value = Decoded.decoded-sub {γ} {δ} σ r t p q
      in
        value i , isProp→PathP
              (λ j → snd (decode-sub-image r t p σ q (value j) j))
              ∣ D.decode {δ} r t , refl , refl ∣₁ refl i

    decode-sub-unique : {γ δ : M.Con} (r : Nat) (t : M.Tm δ)
      (p : M.tyOf {δ} t ≡ (zero , M.universe {δ} r)) (σ : M.Sub γ δ)
      (q : M.tyOf {γ} (M.subTm {γ} {δ} t σ) ≡ (zero , M.universe {γ} r))
      → PathP (λ i → Image.Functional (λ T → decode-sub-image r t p σ q T i))
          (Base.image-functional M.ty-isSet (Image.Singleton M.ty-isSet (D.decode {δ} r t))
            (λ U → M.subTy {γ} {δ} U σ) (λ T U e f → e ∙ sym f))
          (λ T U e f → e ∙ sym f)
    decode-sub-unique r t p σ q = isProp→PathP
      (λ i → Base.functional-prop M.ty-isSet (λ T → decode-sub-image r t p σ q T i))
      (Base.image-functional M.ty-isSet (Image.Singleton M.ty-isSet (D.decode r t))
        (λ U → M.subTy U σ) (λ T U e f → e ∙ sym f))
      (λ T U e f → e ∙ sym f)

