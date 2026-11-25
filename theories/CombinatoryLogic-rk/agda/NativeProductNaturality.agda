{-# OPTIONS --cubical --safe --guardedness #-}
module NativeProductNaturality where
open import PTSPrelude
open import Cubical.Foundations.Prelude using (isProp→PathP)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT
import NativeAlgebra as NA
import NativeInversion as NI
import NormalizedComprehension as NC
import NormalizedInference as I
import NativeTyping as NT
import BoundedReduction as BR
import NormalizedNaturalModel as M
import NormalizedModelComprehension as C
import NormalizedModelLiftLaw as ML
import NormalizedSubstitution as NS
import NormalizedFamilies as F

abstract
  product-sub : {Γ Δ : M.Con} {a b : Nat}
    (A : M.Ty Δ a) (B : M.Ty (M.ext Δ {a} A) b) (σ : M.Sub Γ Δ)
    (T : M.Ty Γ a) → M.subTy {Γ} {Δ} {a} A σ ≡ T
    → (base : M.Sub (M.ext Γ {a} T) Δ) (fresh : M.Tm (M.ext Γ {a} T))
    → base ≡ M.comp {M.ext Γ {a} T} {Γ} {Δ} σ (C.fstS {M.ext Γ {a} T} {Γ} {a} {T} (M.id {M.ext Γ {a} T}))
    → fresh ≡ C.sndS {M.ext Γ {a} T} {Γ} {a} {T} (M.id {M.ext Γ {a} T})
    → (p : M.tyOf {M.ext Γ {a} T} fresh ≡ (a , M.subTy {M.ext Γ {a} T} {Δ} {a} A base))
    → M.subTy {Γ} {Δ} {max (suc a) b} (M.Pi {Δ} {a} {b} A B) σ
      ≡ M.Pi {Γ} {a} {b} T (M.subTy {M.ext Γ {a} T} {M.ext Δ {a} A} {b} B (C.pair {M.ext Γ {a} T} {Δ} {a} {A} base fresh p))
  product-sub {Γ} {Δ} {a} {b} A B σ T e base fresh hb ht p =
      let
        Ω = M.ext Γ {a} T
        out = C.pair {Ω} {Δ} {a} {A} base fresh p
        base-image : (i : BR.Fin (M.length Δ)) → BR.shift (NS.sub-images σ i) ≡ NS.sub-images base i
        base-image i = F.normal-equal
          {t = BR.shift (NS.sub-images σ i)} {u = NS.sub-images base i}
          (NC.normal-renaming BR.fsuc (NS.sub-images σ i) (NS.sub-normal σ i))
          (NS.sub-normal base i)
          (PT.map (λ q → NT.beta-trans
            (NI.beta-path (sym (NA.replace-renaming BR.fsuc (NS.sub-images σ i))))
            (NT.beta-trans q (NI.beta-path (sym (cong (λ ρ → NS.sub-images ρ i) hb)))))
            (F.compose-action-sound {Γ = M.context Δ} {Δ = M.context Γ} {Θ = M.context Ω}
              (M.wellformed Ω) σ (C.fstS {Ω} {Γ} {a} {T} (M.id {Ω})) (BR.var i)))
        images : (i : BR.Fin (suc (M.length Δ)))
          → BR.liftSubstitution (NS.sub-images σ) i ≡ NS.sub-images out i
        images i = NA.fin-cases
          (λ j → BR.liftSubstitution (NS.sub-images σ) j ≡ NS.sub-images out j)
          i (sym (cong I.body ht)) base-image
        raw : ∥ NT.Beta (BR.replace (NS.sub-images σ) (F.term A)) (F.term T) ∥₁
        raw = subst (λ (Z : M.Ty Γ a) → ∥ NT.Beta (BR.replace (NS.sub-images σ) (F.term A)) (F.term Z) ∥₁)
          e (F.pullTy-sound {r = a} {Γ = M.context Δ} {Δ = M.context Γ} (M.wellformed Γ) σ A)
        family : ∥ NT.Beta (BR.replace (BR.liftSubstitution (NS.sub-images σ)) (F.term B))
          (F.term (M.subTy {Ω} {M.ext Δ {a} A} {b} B out)) ∥₁
        family = PT.map (λ q → NT.beta-trans
          (NI.beta-path (cong (λ ρ → BR.replace ρ (F.term B)) (funExt images))) q)
          (F.pullTy-sound {r = b} {Γ = M.context (M.ext Δ {a} A)} {Δ = M.context Ω}
            (M.wellformed Ω) out B)
        left = M.subTy {Γ} {Δ} {max (suc a) b} (M.Pi {Δ} {a} {b} A B) σ
        right = M.Pi {Γ} {a} {b} T (M.subTy {Ω} {M.ext Δ {a} A} {b} B out)
      in F.nf-path {Γ = M.context Γ} {A = BR.U (max (suc a) b)} {t = left} {u = right}
        (F.normal-equal {t = F.term left} {u = F.term right} (F.normal left) (F.normal right)
          (PT.rec3 squash₁ (λ q s t → ∣ NT.beta-trans (NT.beta-sym q) (NA.beta-pi s t) ∣₁)
            (F.pullTy-sound {r = max (suc a) b} {Γ = M.context Δ} {Δ = M.context Γ}
              (M.wellformed Γ) σ (M.Pi {Δ} {a} {b} A B)) raw family))
