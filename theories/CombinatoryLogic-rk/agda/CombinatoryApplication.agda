{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryApplication where

open import PTSPrelude
open import StrongCombinatory
open import SCoherence using (pair-cong; wk-pair; q-sub)

-- Application naturality is admissible with its canonical reindexed
-- certificate. All paths below follow from the existing QIIRT equations.
private
  variable
    Γ Δ Θ : Con
    a r : Nat

q-pair : {A : Ty Δ r} (σ : Sub Γ Δ) (t : Tm Γ)
  (p : tyOf t ≡ (r , subTy A σ))
  → subTm (q A) (pair σ t p) ≡ t
q-pair σ t p = q-sub (pair σ t p) ∙ beta-snd-derived σ t p

-- Lifting followed by comprehension requires only the ordinary type-action
-- composition equation, not an assumed application coherence guard.
lift-pair : (A : Ty Δ a) (σ : Sub Γ Δ) (τ : Sub Θ Γ) (t : Tm Θ)
  (p : tyOf t ≡ (a , subTy (subTy A σ) τ))
  → comp (lift σ A) (pair τ t p)
    ≡ pair (comp σ τ) t (p ∙ λ i → a , ty-comp A σ τ i)
lift-pair A σ τ t p =
  pair-comp-derived (comp σ (wk (subTy A σ))) (q (subTy A σ))
    (liftType σ A) (pair τ t p)
  ∙ pair-cong
      (assoc σ (wk (subTy A σ)) (pair τ t p)
        ∙ cong (comp σ) (wk-pair τ t p))
      (q-pair τ t p) _ _

reindex-argument : (A : Ty Δ a) (x : Tm Δ)
  (px : tyOf x ≡ (a , subTy A id)) (σ : Sub Γ Δ)
  → tyOf (subTm x σ) ≡ (a , subTy (subTy A σ) id)
reindex-argument {a = a} A x px σ =
  cong (λ X → subRanked X σ) px
  ∙ (λ i → a , subTy (ty-id A i) σ)
  ∙ (λ i → a , sym (ty-id (subTy A σ)) i)

single-natural : (A : Ty Δ a) (x : Tm Δ)
  (px : tyOf x ≡ (a , subTy A id)) (σ : Sub Γ Δ)
  → comp (single A x px) σ
    ≡ comp (lift σ A)
        (single (subTy A σ) (subTm x σ) (reindex-argument A x px σ))
single-natural A x px σ =
  pair-comp-derived id x px σ
  ∙ pair-cong (id-left σ ∙ sym (id-right σ)) refl _ _
  ∙ sym (lift-pair A σ id (subTm x σ) (reindex-argument A x px σ))

-- BEGINAPPLICATIONGUARDS
mapAp : {f x : Tm Δ} (d : Ap f x) (σ : Sub Γ Δ)
  → Ap (subTm f σ) (subTm x σ)
mapAp {x = x} d σ = ap ar br (subTy A σ) (subTy B (lift σ A))
  (cong (λ X → subRanked X σ) (Ap.functionType d)
    ∙ (λ i → max (suc ar) br , Pi-sub A B σ i))
  (reindex-argument A x (Ap.argumentType d) σ)
  where
  ar = Ap.domainRank d
  br = Ap.codomainRank d
  A = Ap.domain d
  B = Ap.codomain d

mapAp-type : {f x : Tm Δ} (d : Ap f x) (σ : Sub Γ Δ)
  → subRanked (apTy d) σ ≡ apTy (mapAp d σ)
mapAp-type {x = x} d σ = λ i → Ap.codomainRank d ,
  (ty-comp B (single A x px) σ
    ∙ cong (subTy B) (single-natural A x px σ)
    ∙ sym (ty-comp B (lift σ A)
      (single (subTy A σ) (subTm x σ) (reindex-argument A x px σ)))) i
  where
  A = Ap.domain d
  B = Ap.codomain d
  px = Ap.argumentType d

app-natural : {f x : Tm Δ} (d : Ap f x) (σ : Sub Γ Δ)
  → subTm (runAp d) σ ≡ runAp (mapAp d σ)
app-natural d σ = app-sub d σ (mapAp d σ) (mapAp-type d σ)
-- ENDAPPLICATIONGUARDS

-- The output of the canonical reindexed application therefore has precisely
-- the substituted original result type, without a user-supplied path.
app-natural-typed : {f x : Tm Δ} (d : Ap f x) (σ : Sub Γ Δ)
  → tyOf (runAp (mapAp d σ)) ≡ subRanked (apTy d) σ
app-natural-typed d σ = sym (mapAp-type d σ)

app-map-id : {f x : Tm Γ} (d : Ap f x)
  → runAp (mapAp d id) ≡ runAp d
app-map-id d = sym (app-natural d id) ∙ tm-id (runAp d)

app-map-comp : {f x : Tm Θ} (d : Ap f x)
  (σ : Sub Δ Θ) (τ : Sub Γ Δ)
  → runAp (mapAp (mapAp d σ) τ) ≡ runAp (mapAp d (comp σ τ))
app-map-comp d σ τ = sym (app-natural (mapAp d σ) τ)
  ∙ cong (λ t → subTm t τ) (sym (app-natural d σ))
  ∙ tm-comp (runAp d) σ τ ∙ app-natural d (comp σ τ)

app-map-type-id : {f x : Tm Γ} (d : Ap f x)
  → apTy (mapAp d id) ≡ apTy d
app-map-type-id d = cong tyOf (app-map-id d)

app-map-type-comp : {f x : Tm Θ} (d : Ap f x)
  (σ : Sub Δ Θ) (τ : Sub Γ Δ)
  → apTy (mapAp (mapAp d σ) τ) ≡ apTy (mapAp d (comp σ τ))
app-map-type-comp d σ τ = cong tyOf (app-map-comp d σ τ)
