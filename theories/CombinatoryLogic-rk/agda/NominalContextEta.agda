{-# OPTIONS --cubical --safe --guardedness #-}
module NominalContextEta where

open import PTSPrelude
open import Agda.Primitive using (lzero)
open import Cubical.Foundations.Prelude using (isProp→PathP; toPathP)
open import Cubical.Foundations.HLevels using (hProp)
open import Cubical.Foundations.Transport using (substSubst⁻)
open import Cubical.Data.Sigma using (ΣPathP)
import NominalModel as Interface

module Eta (model : Interface.Model) (E : Interface.Model.Con model → hProp lzero) where
  module M = Interface.Model model

  Package : M.Con → Set
  Package γ = Σ (Σ M.Con (λ δ → fst (E δ))) (λ δ → M.Sub γ (fst δ))

  cast-package : (γ δ η : M.Con) (e : δ ≡ η)
    (z : fst (E η)) (ν : M.Sub γ η)
    → PathP (λ _ → Package γ)
      ((δ , subst (λ δ → fst (E δ)) (sym e) z) , subst (M.Sub γ) (sym e) ν)
      ((η , z) , ν)
  cast-package γ δ η e z ν = ΣPathP
    (ΣPathP (e , isProp→PathP (λ i → snd (E (e i))) _ z) ,
      toPathP (substSubst⁻ (M.Sub γ) e ν))

  eta-package : (γ δ η : M.Con) (r : Nat) (T U : M.Ty δ r)
    (e : M.ext δ T ≡ η) (k : T ≡ U)
    (z : fst (E η)) (z′ : fst (E (M.ext δ U))) (ν : M.Sub γ η)
    (q : M.tyOf {γ} (M.sndS {γ} {δ} {r} {T} (subst (M.Sub γ) (sym e) ν))
      ≡ (r , M.subTy {γ} {δ} U (M.fstS {γ} {δ} {r} {T} (subst (M.Sub γ) (sym e) ν))))
    → ((M.ext δ U , z′) , M.pair {γ} {δ} {r} {U}
        (M.fstS {γ} {δ} {r} {T} (subst (M.Sub γ) (sym e) ν))
        (M.sndS {γ} {δ} {r} {T} (subst (M.Sub γ) (sym e) ν)) q)
      ≡ ((η , z) , ν)
  eta-package γ δ η r T U e k z z′ ν q = sym aligned
    ∙ cong (λ ξ → (M.ext δ T , zT) , ξ) (M.eta-pair {γ} {δ} {r} {T} τ)
    ∙ cast-package γ (M.ext δ T) η e z ν
    where
    τ = subst (M.Sub γ) (sym e) ν
    σ = M.fstS {γ} {δ} {r} {T} τ
    t = M.sndS {γ} {δ} {r} {T} τ
    zT = subst (λ δ → fst (E δ)) (sym e) z
    guard : PathP (λ i → M.tyOf {γ} t ≡ (r , M.subTy {γ} {δ} (k i) σ))
      (M.sndType {γ} {δ} {r} {T} τ) q
    guard = isProp→PathP (λ i → M.rankedSet {γ} (M.tyOf {γ} t) (r , M.subTy {γ} {δ} (k i) σ)) _ q
    witnesses : PathP (λ i → fst (E (M.ext δ (k i)))) zT z′
    witnesses = isProp→PathP (λ i → snd (E (M.ext δ (k i)))) zT z′
    aligned : PathP (λ _ → Package γ)
      ((M.ext δ T , zT) , M.pair {γ} {δ} {r} {T} σ t (M.sndType {γ} {δ} {r} {T} τ))
      ((M.ext δ U , z′) , M.pair {γ} {δ} {r} {U} σ t q)
    aligned i = (M.ext δ (k i) , witnesses i) , M.pair {γ} {δ} {r} {k i} σ t (guard i)
