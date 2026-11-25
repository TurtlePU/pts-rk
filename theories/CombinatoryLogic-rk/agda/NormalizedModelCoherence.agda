{-# OPTIONS --cubical --safe --guardedness #-}
module NormalizedModelCoherence where

-- Arbitrary dependent application certificates in the native normal model.
-- Product parameters, including hidden ranks, are recovered from ORIGINAL
-- sorting and literal normal syntax; no injectivity of max is assumed.
open import PTSPrelude
open import BoundedReduction hiding (app)
import BoundedReduction as Raw
open import NativeTyping using (Term; Typ; Beta)
open import NativeRanks using (sort-rank-unique)
open import NormalizedFamilies
import NormalizedNaturalModel as M
import NormalizedInference as Infer
import NormalizedProducts as P
open import Cubical.Data.Sigma using (_×_; ΣPathP; Σ≡Prop)
open import Cubical.Foundations.Prelude using (J; isProp)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
import Cubical.HITs.PropositionalTruncation as PT

private
  variable n : Nat

-- Equal normal type codes have equal original sorting ranks. In particular,
-- the rank component of RankedTy is not extra information at a fixed code.
ranked-code-injective : {Γ : M.Con} (A B : M.RankedTy Γ)
  → term (snd A) ≡ term (snd B) → A ≡ B
ranked-code-injective {Γ} (a , A) (b , B) p = M.ranked-path {Γ = Γ}
  {A = a , A} {B = b , B} (cong₂ _,_ same-rank p)
  where
  same-rank : a ≡ b
  same-rank = PT.rec2 (isSetℕ a b)
    (λ h k → sort-rank-unique
      (subst (λ t → Typ (M.context Γ) t (U a)) p h) k) (typed A) (typed B)

-- BEGINNORMALPRODUCTCOHERENCE
Parameters : M.Con → Set
Parameters Γ = Σ (M.RankedTy Γ)
  (λ A → M.RankedTy (M.ext Γ (snd A)))

productType : {Γ : M.Con} → Parameters Γ → M.RankedTy Γ
productType {Γ} ((a , A) , (b , B)) = max (suc a) b , M.Pi {Γ} A B
-- ENDNORMALPRODUCTCOHERENCE

private
  domain-code : Term n → Term n
  domain-code (pi A B) = A
  domain-code _ = U zero

  codomain-code : Term n → Term (suc n)
  codomain-code (pi A B) = B
  codomain-code _ = U zero

  codomain-path : {Γ : M.Con} {A A′ : M.RankedTy Γ} (p : A ≡ A′)
    (B : M.RankedTy (M.ext Γ (snd A)))
    (B′ : M.RankedTy (M.ext Γ (snd A′)))
    → term (snd B) ≡ term (snd B′)
    → PathP (λ i → M.RankedTy (M.ext Γ (snd (p i)))) B B′
  codomain-path {Γ} {A} p = J
    (λ A′ p → (B : M.RankedTy (M.ext Γ (snd A)))
      (B′ : M.RankedTy (M.ext Γ (snd A′)))
      → term (snd B) ≡ term (snd B′)
      → PathP (λ i → M.RankedTy (M.ext Γ (snd (p i)))) B B′)
    (λ B B′ e → ranked-code-injective {Γ = M.ext Γ (snd A)} B B′ e) p

-- The premise can forget even the product's own rank: its annotated normal
-- code determines both dependent component types AND their sorting ranks.
product-code-injective : {Γ : M.Con} (p q : Parameters Γ)
  → term (snd (productType {Γ} p)) ≡ term (snd (productType {Γ} q)) → p ≡ q
product-code-injective {Γ} p@((a , A) , (b , B)) q@((a′ , A′) , (b′ , B′)) e =
  ΣPathP (domain-path , codomain-path {Γ} domain-path (b , B) (b′ , B′)
    (cong codomain-code e))
  where
  domain-path : (a , A) ≡ (a′ , A′)
  domain-path = ranked-code-injective {Γ} (a , A) (a′ , A′) (cong domain-code e)

product-injective : {Γ : M.Con} (p q : Parameters Γ)
  → productType {Γ} p ≡ productType {Γ} q → p ≡ q
product-injective {Γ} p q e = product-code-injective {Γ} p q
  (cong (λ X → term (snd X)) e)

-- BEGINNORMALAPCERTIFICATE
record Ap {Γ : M.Con} (f x : M.Tm Γ) : Set where
  constructor ap
  field
    parameters : Parameters Γ
    functionType : M.tyOf {Γ} f ≡ productType {Γ} parameters
    argumentType : M.tyOf {Γ} x ≡ fst parameters
open Ap public
-- ENDNORMALAPCERTIFICATE

-- The argument guard uses A rather than A[id]; M.ty-id gives the equivalent
-- primitive-QIIRT guard. No separate application choice is hidden in Ap.
domainRank : {Γ : M.Con} {f x : M.Tm Γ} → Ap {Γ} f x → Nat
domainRank d = fst (fst (parameters d))

codomainRank : {Γ : M.Con} {f x : M.Tm Γ} → Ap {Γ} f x → Nat
codomainRank d = fst (snd (parameters d))

domain : {Γ : M.Con} {f x : M.Tm Γ} (d : Ap {Γ} f x) → M.Ty Γ (domainRank d)
domain d = snd (fst (parameters d))

codomain : {Γ : M.Con} {f x : M.Tm Γ} (d : Ap {Γ} f x)
  → M.Ty (M.ext Γ (domain d)) (codomainRank d)
codomain d = snd (snd (parameters d))

-- Translate the literal QIIRT's identity-substituted argument guard.
from-primitive-guards : {Γ : M.Con} {a b : Nat}
  (A : M.Ty Γ a) (B : M.Ty (M.ext Γ A) b) (f x : M.Tm Γ)
  → M.tyOf {Γ} f ≡ (max (suc a) b , M.Pi {Γ} A B)
  → M.tyOf {Γ} x ≡ (a , M.subTy {Γ} {Γ} A (M.id {Γ = Γ}))
  → Ap {Γ} f x
from-primitive-guards {Γ} {a} {b} A B f x pf px =
  ap ((a , A) , (b , B)) pf (px ∙ cong (λ C → a , C) (M.ty-id {Γ} A))

primitive-argument-guard : {Γ : M.Con} {f x : M.Tm Γ} (d : Ap {Γ} f x)
  → M.tyOf {Γ} x ≡ (domainRank d ,
    M.subTy {Γ} {Γ} (domain d) (M.id {Γ = Γ}))
primitive-argument-guard {Γ} d = argumentType d ∙
  cong (λ A → domainRank d , A) (sym (M.ty-id {Γ} (domain d)))

private
  View : {Γ : M.Con} (f x : M.Tm Γ) → Set
  View {Γ} f x = Σ (Parameters Γ) λ p →
    (M.tyOf {Γ} f ≡ productType {Γ} p) × (M.tyOf {Γ} x ≡ fst p)

  view : {Γ : M.Con} {f x : M.Tm Γ} → Ap {Γ} f x → View {Γ} f x
  view (ap p pf px) = p , pf , px

  from-view : {Γ : M.Con} {f x : M.Tm Γ} → View {Γ} f x → Ap {Γ} f x
  from-view (p , pf , px) = ap p pf px

ap-isProp : {Γ : M.Con} {f x : M.Tm Γ} → isProp (Ap {Γ} f x)
ap-isProp {Γ} {f} {x} d e = cong (from-view {Γ} {f} {x})
  (Σ≡Prop (λ p → isProp× (M.rankedSet {Γ = Γ} _ _) (M.rankedSet {Γ = Γ} _ _))
    {u = view {Γ} d} {v = view {Γ} e}
    (product-injective {Γ} (parameters d) (parameters e)
      (sym (functionType d) ∙ functionType e)))

runAp : {Γ : M.Con} {f x : M.Tm Γ} → Ap {Γ} f x → M.Tm Γ
runAp {Γ} {f} {x} d = fst (M.app {Γ} (domain d) (codomain d)
  (f , functionType d) (x , argumentType d))

apTy : {Γ : M.Con} {f x : M.Tm Γ} → Ap {Γ} f x → M.RankedTy Γ
apTy {Γ} {x = x} d = codomainRank d ,
  M.appType {Γ} (domain d) (codomain d) (x , argumentType d)

ap-type : {Γ : M.Con} {f x : M.Tm Γ} (d : Ap {Γ} f x)
  → M.tyOf {Γ} (runAp {Γ} d) ≡ apTy {Γ} d
ap-type {Γ} {f} {x} d = snd (M.app {Γ} (domain d) (codomain d)
  (f , functionType d) (x , argumentType d))

-- Soundness refers to the ORIGINAL annotated PTS typing and beta relation.
runAp-typed : {Γ : M.Con} {f x : M.Tm Γ} (d : Ap {Γ} f x)
  → ∥ Typ (M.context Γ) (Infer.body (runAp {Γ} d))
      (term (snd (apTy {Γ} d))) ∥₁
runAp-typed {Γ} d = typed (M.at {Γ = Γ} (snd (apTy {Γ} d))
  (runAp {Γ} d , ap-type {Γ} d))

runAp-sound : {Γ : M.Con} {f x : M.Tm Γ} (d : Ap {Γ} f x)
  → ∥ Beta (Raw.app (Infer.body f) (Infer.body x))
      (Infer.body (runAp {Γ} d)) ∥₁
runAp-sound {Γ} {f} {x} d = P.appNF-sound
  {a = domainRank d} {b = codomainRank d} {Γ = M.context Γ}
  (M.wellformed Γ) (domain d) (codomain d)
  (M.at {Γ = Γ} (M.Pi {Γ} (domain d) (codomain d)) (f , functionType d))
  (M.at {Γ = Γ} (domain d) (x , argumentType d))

apTy-sound : {Γ : M.Con} {f x : M.Tm Γ} (d : Ap {Γ} f x)
  → ∥ Beta (substitute (term (codomain d)) (Infer.body x))
      (term (snd (apTy {Γ} d))) ∥₁
apTy-sound {Γ} {x = x} d = P.appType-sound
  {a = domainRank d} {b = codomainRank d} {Γ = M.context Γ}
  (M.wellformed Γ) (domain d) (codomain d)
  (M.at {Γ = Γ} (domain d) (x , argumentType d))

runAp-independent : {Γ : M.Con} {f x : M.Tm Γ} (d e : Ap {Γ} f x)
  → runAp {Γ} d ≡ runAp {Γ} e
runAp-independent {Γ} {f} {x} d e = cong (runAp {Γ} {f} {x}) (ap-isProp {Γ} d e)

apTy-independent : {Γ : M.Con} {f x : M.Tm Γ} (d e : Ap {Γ} f x)
  → apTy {Γ} d ≡ apTy {Γ} e
apTy-independent {Γ} {f} {x} d e = cong (apTy {Γ} {f} {x}) (ap-isProp {Γ} d e)
