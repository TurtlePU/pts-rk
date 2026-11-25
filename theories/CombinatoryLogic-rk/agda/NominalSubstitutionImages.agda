{-# OPTIONS --cubical --safe --guardedness #-}
module NominalSubstitutionImages where
open import PTSPrelude
open import NominalModel using (Model)
open import NominalStructure using (body)
import NominalStructure
import NominalOperations as N
import NormalizedNaturalModel as M
import NormalizedFamilies as F
import NormalizedSubstitution as NS
import BoundedReduction as R
import NativeTyping as T
open import NativeInversion using (beta-path)
open import FiniteSyntax using (Fin; fzero; fsuc)
open import NativeAlgebra using (fin-cases)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
import Cubical.HITs.PropositionalTruncation as PT
open import NominalModelCodes using (collapse)

record Actions (m : Model) : Set where
  open NominalStructure.Structure m
  field
    identity : {Γ : Con} → NS.sub-images (N.rawSub (id {Γ})) ≡ R.var
    pairing : {Γ Δ : Con} {r : Nat} {A : Ty Δ r} (σ : Sub Γ Δ) (t : Tm Γ)
      (p : tyOf t ≡ (r , subTy A σ))
      → NS.sub-images (N.rawSub (pair {A = A} σ t p))
        ≡ (λ i → R.caseFin i (body t) (NS.sub-images (N.rawSub σ)))
    composition : {Γ Δ Θ : Con} (σ : Sub Δ Θ) (τ : Sub Γ Δ) (i : Fin (M.length (N.rawCon Θ)))
      → ∥ T.Beta (R.replace (NS.sub-images (N.rawSub τ)) (NS.sub-images (N.rawSub σ) i))
          (NS.sub-images (N.rawSub (comp σ τ)) i) ∥₁

module Laws (m : Model) (acts : Actions m)
  (q-code : {Γ : N.Con} {r : Nat} (D : N.Ty Γ r)
    → body (NominalStructure.Structure.q m D) ≡ R.var fzero)
  (wk-images : {Γ : N.Con} {r : Nat} (D : N.Ty Γ r)
    → NS.sub-images (N.rawSub (NominalStructure.Structure.wk m D)) ≡ (λ i → R.var (fsuc i))) where
  open NominalStructure.Structure m
  open Actions acts
  abstract
    lift-wk-images : {Γ : Con} {a r : Nat} (D : Ty Γ r) (A : Ty Γ a)
      → NS.sub-images (N.rawSub (lift (wk D) A)) ≡ (λ i → R.var (R.liftRenaming fsuc i))
    lift-wk-images {Γ} {a} {r} D A = pairing base fresh guard ∙ funExt
      (λ i → fin-cases (λ i → R.caseFin i (body fresh) (NS.sub-images (N.rawSub base))
          ≡ R.var (R.liftRenaming fsuc i)) i (q-code B) tail)
      where
      B : Ty (ext Γ D) a
      B = subTy A (wk D)
      base : Sub (ext (ext Γ D) B) Γ
      base = comp (wk D) (wk B)
      fresh : Tm (ext (ext Γ D) B)
      fresh = q B
      guard : tyOf fresh ≡ (a , subTy A base)
      guard = lift-guard (wk D) A
      tail : (j : Fin (M.length (N.rawCon Γ))) → NS.sub-images (N.rawSub base) j ≡ R.var (fsuc (fsuc j))
      tail j = F.normal-equal (NS.sub-normal (N.rawSub base) j) tt
        (PT.map (λ p → T.beta-trans (T.beta-sym p) (beta-path
          (cong (R.replace (NS.sub-images (N.rawSub (wk B)))) (cong (λ f → f j) (wk-images D))
            ∙ cong (λ f → f (fsuc j)) (wk-images B)))) (composition (wk D) (wk B) j))

    return-q-images : {Γ : Con} {a : Nat} (D : Ty Γ a)
      → NS.sub-images (N.rawSub (single (subTy D (wk D)) (q D) (qGuard D)))
        ≡ (λ i → R.var (collapse i))
    return-q-images {Γ} {a} D = pairing id (q D) (qGuard D) ∙ funExt
      (λ i → fin-cases (λ i → R.caseFin i (body (q D)) (NS.sub-images (N.rawSub (id {ext Γ D})))
        ≡ R.var (collapse i)) i (q-code D) (λ j → cong (λ f → f j) identity))
