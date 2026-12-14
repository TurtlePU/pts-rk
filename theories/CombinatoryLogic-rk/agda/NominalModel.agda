{-# OPTIONS --cubical --safe --guardedness #-}
module NominalModel where
open import PTSPrelude
import NominalOperations as N

-- Ordinary target operations and laws; no source syntax or interpretation occurs.
record Model : Set where
  Con = N.Con
  Ty = N.Ty
  Tm = N.Tm
  Sub = N.Sub
  RankedTy = N.RankedTy
  ε = N.ε
  ext = N.ext
  con-isSet = N.con-isSet
  ty-isSet = N.ty-isSet
  tm-isSet = N.tm-isSet
  sub-isSet = N.sub-isSet
  rankedSet = N.rankedSet
  field
    tyOf : {Γ : Con} → Tm Γ → RankedTy Γ
    id : {Γ : Con} → Sub Γ Γ
    comp : {Γ Δ Θ : Con} → Sub Δ Θ → Sub Γ Δ → Sub Γ Θ
    eps : {Γ : Con} → Sub Γ ε
    subTy : {Γ Δ : Con} {r : Nat} → Ty Δ r → Sub Γ Δ → Ty Γ r
    subTm : {Γ Δ : Con} → Tm Δ → Sub Γ Δ → Tm Γ
    fstS : {Γ Δ : Con} {r : Nat} {A : Ty Δ r} → Sub Γ (ext Δ A) → Sub Γ Δ
    sndS : {Γ Δ : Con} {r : Nat} {A : Ty Δ r} → Sub Γ (ext Δ A) → Tm Γ
    pair : {Γ Δ : Con} {r : Nat} {A : Ty Δ r} (σ : Sub Γ Δ) (t : Tm Γ)
      → tyOf {Γ} t ≡ (r , subTy {Γ} {Δ} A σ) → Sub Γ (ext Δ A)
    universe : {Γ : Con} → Nat → Ty Γ zero
    univ : {Γ : Con} → Nat → Tm Γ
    El : {Γ : Con} (r : Nat) (t : Tm Γ)
      → tyOf {Γ} t ≡ (zero , universe {Γ} r) → Ty Γ r
    Pi : {Γ : Con} {a b : Nat} (A : Ty Γ a) → Ty (ext Γ A) b → Ty Γ (max (suc a) b)

  subRanked : {Γ Δ : Con} → RankedTy Δ → Sub Γ Δ → RankedTy Γ
  subRanked {Γ} {Δ} (r , A) σ = r , subTy {Γ} {Δ} {r} A σ
  field
    id-left : {Γ Δ : Con} (σ : Sub Γ Δ) → comp {Γ} {Δ} {Δ} (id {Δ}) σ ≡ σ
    id-right : {Γ Δ : Con} (σ : Sub Γ Δ) → comp {Γ} {Γ} {Δ} σ (id {Γ}) ≡ σ
    assoc : {Γ Δ Θ Ξ : Con} (σ : Sub Θ Ξ) (τ : Sub Δ Θ) (ν : Sub Γ Δ)
      → comp {Γ} {Δ} {Ξ} (comp {Δ} {Θ} {Ξ} σ τ) ν
        ≡ comp {Γ} {Θ} {Ξ} σ (comp {Γ} {Δ} {Θ} τ ν)
    eps-unique : {Γ : Con} (σ : Sub Γ ε) → σ ≡ eps {Γ}
    ty-id : {Γ : Con} {r : Nat} (A : Ty Γ r) → subTy {Γ} {Γ} A (id {Γ}) ≡ A
    ty-comp : {Γ Δ Θ : Con} {r : Nat} (A : Ty Θ r) (σ : Sub Δ Θ) (τ : Sub Γ Δ)
      → subTy {Γ} {Δ} (subTy {Δ} {Θ} A σ) τ
        ≡ subTy {Γ} {Θ} A (comp {Γ} {Δ} {Θ} σ τ)
    type-sub : {Γ Δ : Con} (t : Tm Δ) (σ : Sub Γ Δ)
      → tyOf {Γ} (subTm {Γ} {Δ} t σ) ≡ subRanked {Γ} {Δ} (tyOf {Δ} t) σ
    tm-id : {Γ : Con} (t : Tm Γ) → subTm {Γ} {Γ} t (id {Γ}) ≡ t
    tm-comp : {Γ Δ Θ : Con} (t : Tm Θ) (σ : Sub Δ Θ) (τ : Sub Γ Δ)
      → subTm {Γ} {Δ} (subTm {Δ} {Θ} t σ) τ
        ≡ subTm {Γ} {Θ} t (comp {Γ} {Δ} {Θ} σ τ)
    U-sub : {Γ Δ : Con} (σ : Sub Γ Δ) (r : Nat)
      → subTy {Γ} {Δ} (universe {Δ} r) σ ≡ universe {Γ} r
    univ-sub : {Γ Δ : Con} (σ : Sub Γ Δ) (r : Nat)
      → subTm {Γ} {Δ} (univ {Δ} r) σ ≡ univ {Γ} r
    univ-type : {Γ : Con} (r : Nat) → tyOf {Γ} (univ {Γ} r) ≡ (zero , universe {Γ} zero)
    sndType : {Γ Δ : Con} {r : Nat} {A : Ty Δ r} (σ : Sub Γ (ext Δ A))
      → tyOf {Γ} (sndS {Γ} {Δ} {r} {A} σ)
        ≡ (r , subTy {Γ} {Δ} A (fstS {Γ} {Δ} {r} {A} σ))
    El-univ : {Γ : Con} (r : Nat)
      → El {Γ} zero (univ {Γ} r) (univ-type {Γ} r) ≡ universe {Γ} r
    El-sub : {Γ Δ : Con} (σ : Sub Γ Δ) (r : Nat) (t : Tm Δ)
      (p : tyOf {Δ} t ≡ (zero , universe {Δ} r))
      (q : tyOf {Γ} (subTm {Γ} {Δ} t σ) ≡ (zero , universe {Γ} r))
      → subTy {Γ} {Δ} (El {Δ} r t p) σ ≡ El {Γ} r (subTm {Γ} {Δ} t σ) q
    beta-fst : {Γ Δ : Con} {r : Nat} {A : Ty Δ r} (σ : Sub Γ Δ) (t : Tm Γ)
      (p : tyOf {Γ} t ≡ (r , subTy {Γ} {Δ} A σ))
      → fstS {Γ} {Δ} {r} {A} (pair {Γ} {Δ} {r} {A} σ t p) ≡ σ
    beta-snd : {Γ Δ : Con} {r : Nat} {A : Ty Δ r} (σ : Sub Γ Δ) (t : Tm Γ)
      (p : tyOf {Γ} t ≡ (r , subTy {Γ} {Δ} A σ))
      → sndS {Γ} {Δ} {r} {A} (pair {Γ} {Δ} {r} {A} σ t p) ≡ t
    eta-pair : {Γ Δ : Con} {r : Nat} {A : Ty Δ r} (σ : Sub Γ (ext Δ A))
      → pair {Γ} {Δ} {r} {A} (fstS {Γ} {Δ} {r} {A} σ)
        (sndS {Γ} {Δ} {r} {A} σ) (sndType {Γ} {Δ} {r} {A} σ) ≡ σ
    pair-guard-independent : {Γ Δ : Con} {r : Nat} {A : Ty Δ r}
      (σ : Sub Γ Δ) (t : Tm Γ) (p q : tyOf {Γ} t ≡ (r , subTy {Γ} {Δ} A σ))
      → pair {Γ} {Δ} {r} {A} σ t p ≡ pair {Γ} {Δ} {r} {A} σ t q
    pair-comp-with-guard : {Γ Δ Θ : Con} {r : Nat} {A : Ty Θ r}
      (σ : Sub Δ Θ) (t : Tm Δ) (p : tyOf {Δ} t ≡ (r , subTy {Δ} {Θ} A σ))
      (τ : Sub Γ Δ)
      (q : tyOf {Γ} (subTm {Γ} {Δ} t τ) ≡ (r , subTy {Γ} {Θ} A (comp {Γ} {Δ} {Θ} σ τ)))
      → comp {Γ} {Δ} {ext Θ A} (pair {Δ} {Θ} {r} {A} σ t p) τ
        ≡ pair {Γ} {Θ} {r} {A} (comp {Γ} {Δ} {Θ} σ τ) (subTm {Γ} {Δ} t τ) q
    product-sub : {Γ Δ : Con} {a b : Nat} (A : Ty Δ a) (B : Ty (ext Δ A) b) (σ : Sub Γ Δ)
      (T : Ty Γ a) → subTy {Γ} {Δ} A σ ≡ T
      → (base : Sub (ext Γ T) Δ) (fresh : Tm (ext Γ T))
      → base ≡ comp {ext Γ T} {Γ} {Δ} σ (fstS {ext Γ T} {Γ} {a} {T} (id {ext Γ T}))
      → fresh ≡ sndS {ext Γ T} {Γ} {a} {T} (id {ext Γ T})
      → (p : tyOf {ext Γ T} fresh ≡ (a , subTy {ext Γ T} {Δ} A base))
      → subTy {Γ} {Δ} (Pi {Δ} A B) σ
        ≡ Pi {Γ} T (subTy {ext Γ T} {ext Δ A} B (pair {ext Γ T} {Δ} {a} {A} base fresh p))
