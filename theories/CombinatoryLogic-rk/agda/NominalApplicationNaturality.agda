{-# OPTIONS --cubical --safe --guardedness #-}
module NominalApplicationNaturality where
open import PTSPrelude
open import NominalModel using (Model)
open import NominalModelApplication using (Application)
open import NominalStructure using (body)
import NominalStructure
import NominalOperations as N
import NormalizedNaturalModel as Native
import NormalizedInference as I
import NormalizedFamilies as F
import NormalizedSubstitution as Sub
import BoundedReduction as R
open import NativeTyping using (Beta; beta-sym; beta-trans)
open import NativeAlgebra using (beta-app; beta-replace)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT

module Laws (m : Model) (application : Application m)
  (reindexTm : {Γ Δ : N.Con} → N.Tm Δ → N.Sub Γ Δ → N.Tm Γ)
  (sound : {Γ Δ : N.Con} (t : N.Tm Δ) (σ : N.Sub Γ Δ)
    → ∥ Beta (R.replace (Sub.sub-images (N.rawSub σ)) (body t)) (body (reindexTm t σ)) ∥₁) where
  open NominalStructure.Structure m
  open Application application

  abstract
    app-sub : {Γ Δ : Con} {a b c d : Nat}
      (A : Ty Δ a) (B : Ty (ext Δ A) b) (f x : Tm Δ)
      (pf : tyOf f ≡ (max (suc a) b , Pi A B)) (px : tyOf x ≡ (a , subTy A id))
      (σ : Sub Γ Δ) (D : Ty Γ c) (E : Ty (ext Γ D) d)
      (qf : tyOf (reindexTm f σ) ≡ (max (suc c) d , Pi D E))
      (qx : tyOf (reindexTm x σ) ≡ (c , subTy D id))
      → reindexTm (apply A B f x pf px) σ
        ≡ apply D E (reindexTm f σ) (reindexTm x σ) qf qx
    app-sub {Γ} {Δ} A B f x pf px σ D E qf qx = cong (N.tm {Γ})
      (I.tm-path {Γ = Native.context (N.rawCon Γ)}
        {t = N.rawTm (reindexTm (apply A B f x pf px) σ)}
        {u = N.rawTm (apply D E (reindexTm f σ) (reindexTm x σ) qf qx)}
        (F.normal-equal
          {t = body (reindexTm (apply A B f x pf px) σ)}
          {u = body (apply D E (reindexTm f σ) (reindexTm x σ) qf qx)}
          (I.body-normal (N.rawTm (reindexTm (apply A B f x pf px) σ)))
          (I.body-normal (N.rawTm (apply D E (reindexTm f σ) (reindexTm x σ) qf qx)))
          (PT.rec3 squash₁ (λ p q h → PT.rec2 squash₁
            (λ hf hx → ∣ beta-trans (beta-sym p)
              (beta-trans (beta-replace (Sub.sub-images (N.rawSub σ)) (beta-sym q))
                (beta-trans (beta-app hf hx) h)) ∣₁)
            (sound f σ) (sound x σ))
            (sound (apply A B f x pf px) σ)
            (apply-sound A B f x pf px)
            (apply-sound D E (reindexTm f σ) (reindexTm x σ) qf qx))))
