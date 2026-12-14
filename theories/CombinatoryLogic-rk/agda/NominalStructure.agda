{-# OPTIONS --cubical --safe --guardedness #-}
module NominalStructure where
open import PTSPrelude
open import NominalModel using (Model)
import NominalOperations as N
import NormalizedNaturalModel as Native
import NormalizedFamilies as F
import NormalizedInference as I
import BoundedReduction as R

code : {Γ : N.Con} {r : Nat} → N.Ty Γ r → R.Raw Nat (Native.length (N.rawCon Γ))
code T = F.term (N.rawTy T)
body : {Γ : N.Con} → N.Tm Γ → R.Raw Nat (Native.length (N.rawCon Γ))
body t = I.body (N.rawTm t)

module Structure (m : Model) where
  open Model m public
  wk : {Γ : Con} {r : Nat} (A : Ty Γ r) → Sub (ext Γ A) Γ
  wk {Γ} {r} A = fstS {ext Γ A} {Γ} {r} {A} (id {ext Γ A})
  q : {Γ : Con} {r : Nat} (A : Ty Γ r) → Tm (ext Γ A)
  q {Γ} {r} A = sndS {ext Γ A} {Γ} {r} {A} (id {ext Γ A})
  qGuard : {Γ : Con} {r : Nat} (A : Ty Γ r)
    → tyOf (q A) ≡ (r , subTy (subTy A (wk A)) id)
  qGuard {Γ} {r} A = sndType (id {ext Γ A})
    ∙ cong {A = Ty (ext Γ A) r} {B = λ _ → RankedTy (ext Γ A)}
      (λ T → r , T) (sym (ty-id (subTy A (wk A))))
  varUType : {Γ : Con} (r : Nat) → tyOf (q (universe {Γ} r)) ≡ (zero , universe r)
  varUType {Γ} r = sndType (id {ext Γ (universe r)})
    ∙ cong {A = Ty (ext Γ (universe r)) zero} {B = λ _ → RankedTy (ext Γ (universe r))}
      (λ T → zero , T) (U-sub (wk (universe {Γ} r)) r)
  varEl : {Γ : Con} (r : Nat) → Ty (ext Γ (universe r)) r
  varEl {Γ} r = El r (q (universe r)) (varUType {Γ} r)
  lift-guard : {Γ Δ : Con} {r : Nat} (σ : Sub Γ Δ) (A : Ty Δ r)
    → tyOf (q (subTy A σ)) ≡ (r , subTy A (comp σ (wk (subTy A σ))))
  lift-guard {Γ} {Δ} {r} σ A = sndType (id {ext Γ (subTy A σ)})
    ∙ cong {A = Ty (ext Γ (subTy A σ)) r} {B = λ _ → RankedTy (ext Γ (subTy A σ))}
      (λ T → r , T) (ty-comp A σ (wk (subTy A σ)))
  lift : {Γ Δ : Con} {r : Nat} (σ : Sub Γ Δ) (A : Ty Δ r)
    → Sub (ext Γ (subTy A σ)) (ext Δ A)
  lift σ A = pair (comp σ (wk (subTy A σ))) (q (subTy A σ)) (lift-guard σ A)
  single : {Γ : Con} {r : Nat} (A : Ty Γ r) (x : Tm Γ)
    → tyOf x ≡ (r , subTy A id) → Sub Γ (ext Γ A)
  single A x p = pair {A = A} id x p
