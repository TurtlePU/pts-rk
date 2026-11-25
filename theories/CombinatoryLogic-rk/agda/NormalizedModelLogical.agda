{-# OPTIONS --cubical --safe --guardedness #-}
module NormalizedModelLogical where

-- Logical substitution laws in the common native normal model. Every
-- decoding/application guard is derived; the laws allow arbitrary valid
-- guards, not only the witnesses selected by these constructions.
open import PTSPrelude
open import BoundedReduction hiding (app)
open import NativeTyping using (Beta; beta-sym; beta-trans)
open import NativeAlgebra using (beta-app; beta-pi; beta-replace)
open import NormalizedFamilies
import NormalizedSubstitution as S
import NormalizedProducts as P
import NormalizedInference as I
import NormalizedNaturalModel as M
import NormalizedModelComprehension as C
import NormalizedModelCoherence as A
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT

U-sub : {Γ Δ : M.Con} (σ : M.Sub Γ Δ) (r : Nat)
  → M.subTy {Γ} {Δ} (M.universe {Δ} r) σ ≡ M.universe {Γ} r
U-sub {Γ} {Δ} σ r = P.universeNF-natural
  {Γ = M.context Δ} {Δ = M.context Γ} (M.wellformed Γ) σ r

univ-sub : {Γ Δ : M.Con} (σ : M.Sub Γ Δ) (r : Nat)
  → M.subTm {Γ} {Δ} (M.univ {Δ} r) σ ≡ M.univ {Γ} r
univ-sub {Γ} {Δ} σ r = I.tm-path {Γ = M.context Γ}
  {t = M.subTm {Γ} {Δ} (M.univ {Δ} r) σ} {u = M.univ {Γ} r}
  (normal-equal
    {t = I.body (M.subTm {Γ} {Δ} (M.univ {Δ} r) σ)} {u = U r}
    (I.body-normal (M.subTm {Γ} {Δ} (M.univ {Δ} r) σ)) tt
    (PT.map beta-sym (M.subTm-sound {Γ} {Δ} (M.univ {Δ} r) σ)))

El-sub-guard : {Γ Δ : M.Con} (σ : M.Sub Γ Δ) (r : Nat) (t : M.Tm Δ)
  → M.tyOf {Δ} t ≡ (zero , M.universe {Δ} r)
  → M.tyOf {Γ} (M.subTm {Γ} {Δ} t σ) ≡ (zero , M.universe {Γ} r)
El-sub-guard {Γ} {Δ} σ r t p = M.type-sub {Γ} {Δ} t σ
  ∙ cong (λ X → M.subRanked {Γ} {Δ} X σ) p
  ∙ cong (λ B → zero , B) (U-sub {Γ} {Δ} σ r)

-- The target guard q is arbitrary. Both decoded normal codes normalize
-- the very same original substituted subject.
El-sub : {Γ Δ : M.Con} (σ : M.Sub Γ Δ) (r : Nat) (t : M.Tm Δ)
  (p : M.tyOf {Δ} t ≡ (zero , M.universe {Δ} r))
  (q : M.tyOf {Γ} (M.subTm {Γ} {Δ} t σ) ≡ (zero , M.universe {Γ} r))
  → M.subTy {Γ} {Δ} (M.El {Δ} r t p) σ
    ≡ M.El {Γ} r (M.subTm {Γ} {Δ} t σ) q
El-sub {Γ} {Δ} σ r t p q = nf-path {Γ = M.context Γ} {A = U r}
  {t = M.subTy {Γ} {Δ} (M.El {Δ} r t p) σ}
  {u = M.El {Γ} r (M.subTm {Γ} {Δ} t σ) q}
  (normal-equal
    {t = term (M.subTy {Γ} {Δ} (M.El {Δ} r t p) σ)}
    {u = I.body (M.subTm {Γ} {Δ} t σ)}
    (normal (M.subTy {Γ} {Δ} (M.El {Δ} r t p) σ))
    (I.body-normal (M.subTm {Γ} {Δ} t σ))
    (PT.rec2 squash₁ (λ e f → ∣ beta-trans (beta-sym e) f ∣₁)
      (pullTy-sound (M.wellformed Γ) σ (M.El {Δ} r t p))
      (M.subTm-sound {Γ} {Δ} t σ)))

Pi-sub : {Γ Δ : M.Con} {a b : Nat} (σ : M.Sub Γ Δ)
  (A : M.Ty Δ a) (B : M.Ty (M.ext Δ A) b)
  → M.subTy {Γ} {Δ} (M.Pi {Δ} A B) σ
    ≡ M.Pi {Γ} (M.subTy {Γ} {Δ} A σ)
      (M.subTy {M.ext Γ (M.subTy {Γ} {Δ} A σ)} {M.ext Δ A}
        B (C.lift {Γ} {Δ} σ A))
Pi-sub {Γ} {Δ} {a} {b} σ A B = nf-path {Γ = M.context Γ} {A = U (max (suc a) b)}
  {t = L} {u = R} (normal-equal {t = term L} {u = term R} (normal L) (normal R)
    (PT.rec3 squash₁ (λ p q s → ∣ beta-trans (beta-sym p) (beta-pi q s) ∣₁)
      (pullTy-sound (M.wellformed Γ) σ (M.Pi {Δ} A B))
      (pullTy-sound (M.wellformed Γ) σ A)
      (pullTy-sound (M.wellformed (M.ext Γ (M.subTy {Γ} {Δ} A σ)))
        (C.lift {Γ} {Δ} σ A) B)))
  where
  L : M.Ty Γ (max (suc a) b)
  L = M.subTy {Γ} {Δ} (M.Pi {Δ} A B) σ
  R : M.Ty Γ (max (suc a) b)
  R = M.Pi {Γ} (M.subTy {Γ} {Δ} A σ)
    (M.subTy {M.ext Γ (M.subTy {Γ} {Δ} A σ)} {M.ext Δ A} B (C.lift {Γ} {Δ} σ A))

-- BEGINNORMALAPSUBSTITUTION
subAp : {Γ Δ : M.Con} {f x : M.Tm Δ}
  → A.Ap {Δ} f x → (σ : M.Sub Γ Δ)
  → A.Ap {Γ} (M.subTm {Γ} {Δ} f σ) (M.subTm {Γ} {Δ} x σ)
subAp {Γ} {Δ} {f} {x} (A.ap ((a , T) , (b , B)) pf px) σ = A.ap
  ((a , M.subTy {Γ} {Δ} T σ) ,
   (b , M.subTy {M.ext Γ (M.subTy {Γ} {Δ} T σ)} {M.ext Δ T}
      B (C.lift {Γ} {Δ} σ T)))
  (M.type-sub {Γ} {Δ} f σ
    ∙ cong (λ X → M.subRanked {Γ} {Δ} X σ) pf
    ∙ cong (λ V → max (suc a) b , V) (Pi-sub {Γ} {Δ} σ T B))
  (M.type-sub {Γ} {Δ} x σ
    ∙ cong (λ X → M.subRanked {Γ} {Δ} X σ) px)

app-sub : {Γ Δ : M.Con} {f x : M.Tm Δ}
  (d : A.Ap {Δ} f x) (σ : M.Sub Γ Δ)
  (e : A.Ap {Γ} (M.subTm {Γ} {Δ} f σ) (M.subTm {Γ} {Δ} x σ))
  → M.subTm {Γ} {Δ} (A.runAp {Δ} d) σ ≡ A.runAp {Γ} e
app-sub {Γ} {Δ} {f} {x} d σ e = I.tm-path {Γ = M.context Γ}
  {t = M.subTm {Γ} {Δ} (A.runAp {Δ} d) σ} {u = A.runAp {Γ} e}
  (normal-equal
    {t = I.body (M.subTm {Γ} {Δ} (A.runAp {Δ} d) σ)}
    {u = I.body (A.runAp {Γ} e)}
    (I.body-normal (M.subTm {Γ} {Δ} (A.runAp {Δ} d) σ))
    (I.body-normal (A.runAp {Γ} e))
    (PT.rec3 squash₁ (λ p q h → PT.rec2 squash₁
      (λ hf hx → ∣ beta-trans (beta-sym p)
        (beta-trans (beta-replace (S.sub-images σ) (beta-sym q))
          (beta-trans (beta-app hf hx) h)) ∣₁)
      (M.subTm-sound {Γ} {Δ} f σ) (M.subTm-sound {Γ} {Δ} x σ))
      (M.subTm-sound {Γ} {Δ} (A.runAp {Δ} d) σ)
      (A.runAp-sound {Δ} d) (A.runAp-sound {Γ} e)))
-- ENDNORMALAPSUBSTITUTION

-- The dependent result type is natural too, including its computed rank.
-- This follows from the subject law and computed typing, without choosing
-- the same parameter or proof witnesses in d and e.
app-type-sub : {Γ Δ : M.Con} {f x : M.Tm Δ}
  (d : A.Ap {Δ} f x) (σ : M.Sub Γ Δ)
  (e : A.Ap {Γ} (M.subTm {Γ} {Δ} f σ) (M.subTm {Γ} {Δ} x σ))
  → M.subRanked {Γ} {Δ} (A.apTy {Δ} d) σ ≡ A.apTy {Γ} e
app-type-sub {Γ} {Δ} d σ e =
  sym (cong (λ X → M.subRanked {Γ} {Δ} X σ) (A.ap-type {Δ} d))
  ∙ sym (M.type-sub {Γ} {Δ} (A.runAp {Δ} d) σ)
  ∙ cong (M.tyOf {Γ}) (app-sub {Γ} {Δ} d σ e)
  ∙ A.ap-type {Γ} e
