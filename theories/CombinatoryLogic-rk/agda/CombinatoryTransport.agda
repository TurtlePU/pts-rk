{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryTransport where

-- Congruence in the literal QIIRT along GIVEN dependent annotation paths.
-- No injectivity of products or uniqueness of arbitrary Ap is assumed.
open import PTSPrelude
open import StrongCombinatory
open import CombinatoryApplication using (mapAp; app-natural)
open import CombinatoryLogical using (El-cong)
open import Cubical.Foundations.Prelude using (isProp→PathP; J)

private
  variable
    Γ Δ : Con
    a b : Nat

Parameters : Con → Set
Parameters Γ = Σ (RankedTy Γ) (λ A → RankedTy (ext Γ (snd A)))

parameters : {f x : Tm Γ} → Ap f x → Parameters Γ
parameters d = (Ap.domainRank d , Ap.domain d) ,
  (Ap.codomainRank d , Ap.codomain d)

productType : Parameters Γ → RankedTy Γ
productType ((a , A) , (b , B)) = max (suc a) b , Pi A B

argumentType : Parameters Γ → RankedTy Γ
argumentType ((a , A) , _) = a , subTy A id

-- BEGINAPTRANSPORT
certificate-path : {f f′ x x′ : Tm Γ} (d : Ap f x) (e : Ap f′ x′)
  (pf : f ≡ f′) (px : x ≡ x′) → parameters d ≡ parameters e
  → PathP (λ i → Ap (pf i) (px i)) d e
certificate-path d e pf px p i = ap
  (fst (fst (p i))) (fst (snd (p i))) (snd (fst (p i))) (snd (snd (p i)))
  (isProp→PathP (λ j → rankedSet (tyOf (pf j)) (productType (p j)))
    (Ap.functionType d) (Ap.functionType e) i)
  (isProp→PathP (λ j → rankedSet (tyOf (px j)) (argumentType (p j)))
    (Ap.argumentType d) (Ap.argumentType e) i)

runAp-cong : {f f′ x x′ : Tm Γ} (d : Ap f x) (e : Ap f′ x′)
  → f ≡ f′ → x ≡ x′ → parameters d ≡ parameters e → runAp d ≡ runAp e
runAp-cong d e pf px p i = runAp (certificate-path d e pf px p i)
-- ENDAPTRANSPORT

apTy-cong : {f f′ x x′ : Tm Γ} (d : Ap f x) (e : Ap f′ x′)
  → f ≡ f′ → x ≡ x′ → parameters d ≡ parameters e → apTy d ≡ apTy e
apTy-cong d e pf px p = cong tyOf (runAp-cong d e pf px p)

-- Fixed ranks give a convenient dependent-path version for annotations.
annotation-path : {A A′ : Ty Γ a} {B : Ty (ext Γ A) b} {B′ : Ty (ext Γ A′) b}
  (p : A ≡ A′) → PathP (λ i → Ty (ext Γ (p i)) b) B B′
  → PathP (λ _ → Parameters Γ) ((a , A) , (b , B)) ((a , A′) , (b , B′))
annotation-path {a = a} {b = b} p q i = (a , p i) , (b , q i)

app-guarded-cong : {A A′ : Ty Γ a} {B : Ty (ext Γ A) b} {B′ : Ty (ext Γ A′) b}
  {f f′ x x′ : Tm Γ} (pA : A ≡ A′)
  (pB : PathP (λ i → Ty (ext Γ (pA i)) b) B B′)
  (pf : f ≡ f′) (px : x ≡ x′)
  (hf : tyOf f ≡ (max (suc a) b , Pi A B))
  (hf′ : tyOf f′ ≡ (max (suc a) b , Pi A′ B′))
  (hx : tyOf x ≡ (a , subTy A id)) (hx′ : tyOf x′ ≡ (a , subTy A′ id))
  → app-guarded A B f x hf hx ≡ app-guarded A′ B′ f′ x′ hf′ hx′
app-guarded-cong {a = a} {b = b} {A} {A′} {B} {B′} pA pB pf px hf hf′ hx hx′ =
  runAp-cong (ap a b A B hf hx) (ap a b A′ B′ hf′ hx′) pf px
    (annotation-path pA pB)

-- Naturality may use any certificate with explicitly equal annotations.
app-natural-along : {f x : Tm Δ} (d : Ap f x) (σ : Sub Γ Δ)
  {f′ x′ : Tm Γ} (e : Ap f′ x′)
  → subTm f σ ≡ f′ → subTm x σ ≡ x′
  → parameters (mapAp d σ) ≡ parameters e
  → subTm (runAp d) σ ≡ runAp e
app-natural-along d σ e pf px p = app-natural d σ
  ∙ runAp-cong (mapAp d σ) e pf px p

-- For universe-valued applications the primitive app-sub equation needs
-- no comparison of dependent annotations: its result guard follows from
-- the two ordinary universe typings and U-sub alone.
app-natural-universe : {f x : Tm Δ} (d : Ap f x) (r : Nat)
  (pd : apTy d ≡ (zero , U r)) (σ : Sub Γ Δ)
  (e : Ap (subTm f σ) (subTm x σ)) (pe : apTy e ≡ (zero , U r))
  → subTm (runAp d) σ ≡ runAp e
app-natural-universe d r pd σ e pe = app-sub d σ e
  (cong (λ T → subRanked T σ) pd ∙ (λ i → zero , U-sub r σ i) ∙ sym pe)

ElApp-natural : {f x : Tm Δ} (d : Ap f x) (r : Nat)
  (pd : apTy d ≡ (zero , U r)) (σ : Sub Γ Δ)
  (e : Ap (subTm f σ) (subTm x σ)) (pe : apTy e ≡ (zero , U r))
  → subTy (ElApp d r pd) σ ≡ ElApp e r pe
ElApp-natural d r pd σ e pe = El-sub-derived r (runAp d) pd σ
  ∙ El-cong r (app-natural-universe d r pd σ e pe) _ pe

-- Transport only the function/argument endpoints, keeping the primitive
-- result-type guard explicit. This is ordinary equality elimination.
app-natural-result : {f x : Tm Δ} (d : Ap f x) (σ : Sub Γ Δ)
  {f′ x′ : Tm Γ} (pf : subTm f σ ≡ f′) (px : subTm x σ ≡ x′)
  (e : Ap f′ x′) → subRanked (apTy d) σ ≡ apTy e
  → subTm (runAp d) σ ≡ runAp e
app-natural-result {Γ = Γ} {f = f} {x} d σ pf = J
  (λ f′ pf → {x′ : Tm Γ} (px : subTm x σ ≡ x′) (e : Ap f′ x′)
    → subRanked (apTy d) σ ≡ apTy e → subTm (runAp d) σ ≡ runAp e)
  (λ {x′} px → J
    (λ x′ px → (e : Ap (subTm f σ) x′)
      → subRanked (apTy d) σ ≡ apTy e → subTm (runAp d) σ ≡ runAp e)
    (λ e p → app-sub d σ e p) px) pf

ElApp-natural-along : {f x : Tm Δ} (d : Ap f x) (r : Nat)
  (pd : apTy d ≡ (zero , U r)) (σ : Sub Γ Δ)
  {f′ x′ : Tm Γ} (pf : subTm f σ ≡ f′) (px : subTm x σ ≡ x′)
  (e : Ap f′ x′) (pe : apTy e ≡ (zero , U r))
  → subTy (ElApp d r pd) σ ≡ ElApp e r pe
ElApp-natural-along d r pd σ pf px e pe = El-sub-derived r (runAp d) pd σ
  ∙ El-cong r (app-natural-result d σ pf px e
    (cong (λ T → subRanked T σ) pd ∙ (λ i → zero , U-sub r σ i) ∙ sym pe)) _ pe

retargetAp : {f f′ x x′ : Tm Γ} (d : Ap f x) → f ≡ f′ → x ≡ x′ → Ap f′ x′
retargetAp d pf px = ap (Ap.domainRank d) (Ap.codomainRank d)
  (Ap.domain d) (Ap.codomain d)
  (sym (cong tyOf pf) ∙ Ap.functionType d)
  (sym (cong tyOf px) ∙ Ap.argumentType d)

-- Finite application spines reindex with all intermediate guards derived.
abstract
  mapSpine : ∀ {n} {h : Tm Δ} (sp : Spine h n) (σ : Sub Γ Δ)
    → Σ (Spine (subTm h σ) n) (λ sp′ → subTm (run sp) σ ≡ run sp′)
  mapSpine {n = zero} sp σ = done , refl
  mapSpine {n = suc n} sp σ =
    let previous = fst (spineData sp)
        x = fst (snd (spineData sp))
        d = snd (snd (spineData sp))
        mapped = mapSpine {n = n} previous σ
        sp′ = fst mapped
        p = snd mapped
        e = retargetAp (mapAp d σ) p refl
    in step sp′ (subTm x σ) e , app-natural d σ ∙ runAp-cong (mapAp d σ) e p refl refl

abstract
  retargetSpine : ∀ {n} {h h′ : Tm Γ} (sp : Spine h n) → h ≡ h′
    → Σ (Spine h′ n) (λ sp′ → run sp ≡ run sp′)
  retargetSpine {n = n} sp = J
    (λ h′ p → Σ (Spine h′ n) (λ sp′ → run sp ≡ run sp′)) (sp , refl)

  mapSpine-along : ∀ {n} {h : Tm Δ} (sp : Spine h n) (σ : Sub Γ Δ)
    {h′ : Tm Γ} → subTm h σ ≡ h′
    → Σ (Spine h′ n) (λ sp′ → subTm (run sp) σ ≡ run sp′)
  mapSpine-along sp σ p with mapSpine sp σ
  ... | sp′ , q with retargetSpine sp′ p
  ... | sp″ , r = sp″ , q ∙ r
