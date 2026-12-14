{-# OPTIONS --cubical --safe --guardedness #-}
module NormalizedModelComprehension where

-- Comprehension at the common natural-model interface. Substitutions have
-- QIIRT direction; term guards retain both the computed rank and normal type.
open import PTSPrelude
open import BoundedReduction hiding (app; single)
open import NativeTyping using (Beta; beta-sym; beta-trans)
open import NativeAlgebra using (fin-cases)
open import NormalizedFamilies
open import NormalizedNaturalModel
import NormalizedSubstitution as S
import NormalizedComprehension as C
import NormalizedInference as I
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT

private
  variable
    Γ Δ Θ : Con
    r : Nat

eps : {Γ : Con} → Sub Γ ε
eps {Γ} = C.terminalNF (context Γ)

eps-unique : {Γ : Con} (σ : Sub Γ ε) → σ ≡ eps {Γ}
eps-unique {Γ} = C.terminal-unique {Δ = context Γ}

projection : {Γ : Con} {r : Nat} (A : Ty Γ r) → Sub (ext Γ A) Γ
projection {Γ} A = C.projectionNF (context Γ) (term A)

-- BEGINMODELCOMPREHENSION
fstS : {Γ Δ : Con} {r : Nat} {A : Ty Δ r}
  → Sub Γ (ext Δ A) → Sub Γ Δ
fstS {Γ} {Δ} {A = A} = C.restrictNF
  {Γ = context Δ} {Δ = context Γ} {A = term A}

sndS : {Γ Δ : Con} {r : Nat} {A : Ty Δ r}
  → Sub Γ (ext Δ A) → Tm Γ
sndS {Γ} {Δ} {A = A} σ = I.from-normal {Γ = context Γ}
  (C.lastTypedNF {Γ = context Δ} {Δ = context Γ} (wellformed Γ) A σ)

sndType : {Γ Δ : Con} {r : Nat} {A : Ty Δ r} (σ : Sub Γ (ext Δ A))
  → tyOf {Γ} (sndS {Γ} {Δ} {A = A} σ)
    ≡ (r , subTy {Γ} {Δ} A (fstS {Γ} {Δ} {A = A} σ))
sndType {Γ} {Δ} {A = A} σ = embed-type {Γ = Γ}
  (subTy {Γ} {Δ} A (fstS {Γ} {Δ} {A = A} σ))
  (C.lastTypedNF {Γ = context Δ} {Δ = context Γ} (wellformed Γ) A σ)

pair : {Γ Δ : Con} {r : Nat} {A : Ty Δ r} (σ : Sub Γ Δ) (t : Tm Γ)
  → tyOf {Γ} t ≡ (r , subTy {Γ} {Δ} A σ) → Sub Γ (ext Δ A)
pair {Γ} {Δ} {A = A} σ t p = C.pairTypedNF
  {Γ = context Δ} {Δ = context Γ} (wellformed Γ) σ A
  (at {Γ = Γ} (subTy {Γ} {Δ} A σ) (t , p))
-- ENDMODELCOMPREHENSION

pairAt : {Γ Δ : Con} {r : Nat} (A : Ty Δ r) (σ : Sub Γ Δ)
  → TmAt Γ (subTy {Γ} {Δ} A σ) → Sub Γ (ext Δ A)
pairAt {Γ} {Δ} A σ (t , p) = pair {Γ} {Δ} {A = A} σ t p

pair-guard-independent : {Γ Δ : Con} {r : Nat} {A : Ty Δ r}
  (σ : Sub Γ Δ) (t : Tm Γ)
  (p q : tyOf {Γ} t ≡ (r , subTy {Γ} {Δ} A σ))
  → pair {Γ} {Δ} {A = A} σ t p ≡ pair {Γ} {Δ} {A = A} σ t q
pair-guard-independent {Γ} {Δ} {A = A} σ t p q = S.sub-path
  {Γ = context (ext Δ A)} {Δ = context Γ}
  {σ = pair {Γ} {Δ} {A = A} σ t p} {τ = pair {Γ} {Δ} {A = A} σ t q}
  (λ i → refl)

beta-fst : {Γ Δ : Con} {r : Nat} {A : Ty Δ r} (σ : Sub Γ Δ) (t : Tm Γ)
  (p : tyOf {Γ} t ≡ (r , subTy {Γ} {Δ} A σ))
  → fstS {Γ} {Δ} {A = A} (pair {Γ} {Δ} {A = A} σ t p) ≡ σ
beta-fst {Γ} {Δ} {A = A} σ t p = C.restrict-pairTyped
  {Γ = context Δ} {Δ = context Γ} (wellformed Γ) σ A
  (at {Γ = Γ} (subTy {Γ} {Δ} A σ) (t , p))

beta-snd : {Γ Δ : Con} {r : Nat} {A : Ty Δ r} (σ : Sub Γ Δ) (t : Tm Γ)
  (p : tyOf {Γ} t ≡ (r , subTy {Γ} {Δ} A σ))
  → sndS {Γ} {Δ} {A = A} (pair {Γ} {Δ} {A = A} σ t p) ≡ t
beta-snd {Γ} {Δ} {A = A} σ t p = I.tm-path {Γ = context Γ}
  {t = sndS {Γ} {Δ} {A = A} (pair {Γ} {Δ} {A = A} σ t p)} {u = t} refl

eta-pair : {Γ Δ : Con} {r : Nat} {A : Ty Δ r} (σ : Sub Γ (ext Δ A))
  → pair {Γ} {Δ} {A = A} (fstS {Γ} {Δ} {A = A} σ)
      (sndS {Γ} {Δ} {A = A} σ) (sndType {Γ} {Δ} {A = A} σ) ≡ σ
eta-pair {Γ} {Δ} {A = A} σ = S.sub-path
  {Γ = context (ext Δ A)} {Δ = context Γ}
  (λ i → fin-cases (λ i → caseFin i (S.sub-images σ fzero)
    (λ j → S.sub-images σ (fsuc j)) ≡ S.sub-images σ i) i refl (λ j → refl))

pair-unique : {Γ Δ : Con} {r : Nat} {A : Ty Δ r} {σ τ : Sub Γ (ext Δ A)}
  → fstS {Γ} {Δ} {A = A} σ ≡ fstS {Γ} {Δ} {A = A} τ
  → sndS {Γ} {Δ} {A = A} σ ≡ sndS {Γ} {Δ} {A = A} τ → σ ≡ τ
pair-unique {Γ} {Δ} {A = A} {σ} {τ} p q = C.pair-unique
  {Γ = context Δ} {Δ = context Γ} {A = term A} {σ = σ} {τ = τ}
  p (cong I.body q)

fst-id : {Γ : Con} {r : Nat} (A : Ty Γ r)
  → fstS {ext Γ A} {Γ} {A = A} (id {Γ = ext Γ A}) ≡ projection {Γ} A
fst-id {Γ} A = C.projection-identity {Γ = context Γ} {A = term A}

q : {Γ : Con} {r : Nat} (A : Ty Γ r) → Tm (ext Γ A)
q {Γ} A = sndS {ext Γ A} {Γ} {A = A} (id {Γ = ext Γ A})

q-type : {Γ : Con} {r : Nat} (A : Ty Γ r)
  → tyOf {ext Γ A} (q {Γ} A) ≡ (r , subTy {ext Γ A} {Γ} A (projection {Γ} A))
q-type {Γ} {r} A = sndType {ext Γ A} {Γ} {A = A} (id {Γ = ext Γ A})
  ∙ cong (λ σ → r , subTy {ext Γ A} {Γ} A σ) (fst-id {Γ} A)

single : {Γ : Con} {r : Nat} (A : Ty Γ r) → TmAt Γ A → Sub Γ (ext Γ A)
single {Γ} {r} A (t , p) = pair {Γ} {Γ} {A = A} (id {Γ = Γ}) t
  (p ∙ cong (λ B → r , B) (sym (ty-id {Γ} A)))

lift : {Γ Δ : Con} {r : Nat} (σ : Sub Γ Δ) (A : Ty Δ r)
  → Sub (ext Γ (subTy {Γ} {Δ} A σ)) (ext Δ A)
lift {Γ} {Δ} σ A = C.liftNF {Γ = context Δ} {Δ = context Γ} (wellformed Γ) σ A

lift-images : {Γ Δ : Con} {r : Nat} (σ : Sub Γ Δ) (A : Ty Δ r)
  → S.sub-images (lift {Γ} {Δ} σ A) ≡ liftSubstitution (S.sub-images σ)
lift-images {Γ} {Δ} σ A = refl

liftType : {Γ Δ : Con} {r : Nat} (σ : Sub Γ Δ) (A : Ty Δ r)
  → tyOf {ext Γ (subTy {Γ} {Δ} A σ)} (q {Γ} (subTy {Γ} {Δ} A σ))
    ≡ (r , subTy {ext Γ (subTy {Γ} {Δ} A σ)} {Δ} A
      (comp {ext Γ (subTy {Γ} {Δ} A σ)} {Γ} {Δ}
        σ (projection {Γ} (subTy {Γ} {Δ} A σ))))
liftType {Γ} {Δ} {r} σ A = q-type {Γ} (subTy {Γ} {Δ} A σ)
  ∙ cong (λ B → r , B)
      (ty-comp {ext Γ (subTy {Γ} {Δ} A σ)} {Γ} {Δ}
        A σ (projection {Γ} (subTy {Γ} {Δ} A σ)))

private
  composition-image : {Γ Δ Θ : Con} (σ : Sub Δ Θ) (τ : Sub Γ Δ) (i : Fin (length Θ))
    → ∥ Beta (raw-act τ (S.sub-images σ i))
      (S.sub-images (comp {Γ} {Δ} {Θ} σ τ) i) ∥₁
  composition-image {Γ} {Δ} {Θ} σ τ i = compose-action-sound
    {Γ = context Θ} {Δ = context Δ} {Θ = context Γ} (wellformed Γ) σ τ (var i)

fst-comp : {Γ Δ Θ : Con} {r : Nat} {A : Ty Θ r}
  (σ : Sub Δ (ext Θ A)) (τ : Sub Γ Δ)
  → fstS {Γ} {Θ} {A = A} (comp {Γ} {Δ} {ext Θ A} σ τ)
    ≡ comp {Γ} {Δ} {Θ} (fstS {Δ} {Θ} {A = A} σ) τ
fst-comp {Γ} {Δ} {Θ} {A = A} σ τ = S.sub-path
  {Γ = context Θ} {Δ = context Γ}
  {σ = fstS {Γ} {Θ} {A = A} (comp {Γ} {Δ} {ext Θ A} σ τ)}
  {τ = comp {Γ} {Δ} {Θ} (fstS {Δ} {Θ} {A = A} σ) τ}
  (λ i → normal-equal
    {t = S.sub-images (comp {Γ} {Δ} {ext Θ A} σ τ) (fsuc i)}
    {u = S.sub-images (comp {Γ} {Δ} {Θ} (fstS {Δ} {Θ} {A = A} σ) τ) i}
    (S.sub-normal (comp {Γ} {Δ} {ext Θ A} σ τ) (fsuc i))
    (S.sub-normal (comp {Γ} {Δ} {Θ} (fstS {Δ} {Θ} {A = A} σ) τ) i)
    (PT.rec2 squash₁ (λ p q → ∣ beta-trans (beta-sym p) q ∣₁)
      (composition-image {Γ} {Δ} {ext Θ A} σ τ (fsuc i))
      (composition-image {Γ} {Δ} {Θ} (fstS {Δ} {Θ} {A = A} σ) τ i)))

snd-comp : {Γ Δ Θ : Con} {r : Nat} {A : Ty Θ r}
  (σ : Sub Δ (ext Θ A)) (τ : Sub Γ Δ)
  → sndS {Γ} {Θ} {A = A} (comp {Γ} {Δ} {ext Θ A} σ τ)
    ≡ subTm {Γ} {Δ} (sndS {Δ} {Θ} {A = A} σ) τ
snd-comp {Γ} {Δ} {Θ} {A = A} σ τ = I.tm-path {Γ = context Γ}
  {t = sndS {Γ} {Θ} {A = A} (comp {Γ} {Δ} {ext Θ A} σ τ)}
  {u = subTm {Γ} {Δ} (sndS {Δ} {Θ} {A = A} σ) τ}
  (normal-equal
    {t = S.sub-images (comp {Γ} {Δ} {ext Θ A} σ τ) fzero}
    {u = I.body (subTm {Γ} {Δ} (sndS {Δ} {Θ} {A = A} σ) τ)}
    (S.sub-normal (comp {Γ} {Δ} {ext Θ A} σ τ) fzero)
    (I.body-normal (subTm {Γ} {Δ} (sndS {Δ} {Θ} {A = A} σ) τ))
    (PT.rec2 squash₁ (λ p q → ∣ beta-trans (beta-sym p) q ∣₁)
      (composition-image {Γ} {Δ} {ext Θ A} σ τ fzero)
      (subTm-sound {Γ} {Δ} (sndS {Δ} {Θ} {A = A} σ) τ)))

pair-comp-type : {Γ Δ Θ : Con} {r : Nat} {A : Ty Θ r}
  (σ : Sub Δ Θ) (t : Tm Δ) (p : tyOf {Δ} t ≡ (r , subTy {Δ} {Θ} A σ))
  (τ : Sub Γ Δ)
  → tyOf {Γ} (subTm {Γ} {Δ} t τ)
    ≡ (r , subTy {Γ} {Θ} A (comp {Γ} {Δ} {Θ} σ τ))
pair-comp-type {Γ} {Δ} {Θ} {r} {A} σ t p τ = type-sub {Γ} {Δ} t τ
  ∙ cong (λ T → subRanked {Γ} {Δ} T τ) p
  ∙ cong (λ B → r , B) (ty-comp {Γ} {Δ} {Θ} A σ τ)

pair-comp : {Γ Δ Θ : Con} {r : Nat} {A : Ty Θ r}
  (σ : Sub Δ Θ) (t : Tm Δ) (p : tyOf {Δ} t ≡ (r , subTy {Δ} {Θ} A σ))
  (τ : Sub Γ Δ)
  → comp {Γ} {Δ} {ext Θ A} (pair {Δ} {Θ} {A = A} σ t p) τ
    ≡ pair {Γ} {Θ} {A = A} (comp {Γ} {Δ} {Θ} σ τ)
      (subTm {Γ} {Δ} t τ) (pair-comp-type {Γ} {Δ} {Θ} {A = A} σ t p τ)
pair-comp {Γ} {Δ} {Θ} {r} {A} σ t p τ = S.sub-path
  {Γ = context (ext Θ A)} {Δ = context Γ} {σ = left} {τ = right}
  (λ i → fin-cases (λ i → S.sub-images left i ≡ S.sub-images right i) i
    (normal-equal {t = S.sub-images left fzero} {u = S.sub-images right fzero}
      (S.sub-normal left fzero) (S.sub-normal right fzero)
      (PT.rec2 squash₁ (λ e f → ∣ beta-trans (beta-sym e) f ∣₁)
        (composition-image {Γ} {Δ} {ext Θ A} (pair {Δ} {Θ} {A = A} σ t p) τ fzero)
        (subTm-sound {Γ} {Δ} t τ)))
    (λ j → normal-equal
      {t = S.sub-images left (fsuc j)} {u = S.sub-images right (fsuc j)}
      (S.sub-normal left (fsuc j)) (S.sub-normal right (fsuc j))
      (PT.rec2 squash₁ (λ e f → ∣ beta-trans (beta-sym e) f ∣₁)
        (composition-image {Γ} {Δ} {ext Θ A} (pair {Δ} {Θ} {A = A} σ t p) τ (fsuc j))
        (composition-image {Γ} {Δ} {Θ} σ τ j))))
  where
  left : Sub Γ (ext Θ A)
  left = comp {Γ} {Δ} {ext Θ A} (pair {Δ} {Θ} {A = A} σ t p) τ
  right : Sub Γ (ext Θ A)
  right = pair {Γ} {Θ} {A = A} (comp {Γ} {Δ} {Θ} σ τ)
    (subTm {Γ} {Δ} t τ) (pair-comp-type {Γ} {Δ} {Θ} {A = A} σ t p τ)

pair-comp-with-guard : {Γ Δ Θ : Con} {r : Nat} {A : Ty Θ r}
  (σ : Sub Δ Θ) (t : Tm Δ) (p : tyOf {Δ} t ≡ (r , subTy {Δ} {Θ} A σ))
  (τ : Sub Γ Δ)
  (q : tyOf {Γ} (subTm {Γ} {Δ} t τ)
    ≡ (r , subTy {Γ} {Θ} A (comp {Γ} {Δ} {Θ} σ τ)))
  → comp {Γ} {Δ} {ext Θ A} (pair {Δ} {Θ} {A = A} σ t p) τ
    ≡ pair {Γ} {Θ} {A = A} (comp {Γ} {Δ} {Θ} σ τ) (subTm {Γ} {Δ} t τ) q
pair-comp-with-guard {Γ} {Δ} {Θ} {A = A} σ t p τ q =
  pair-comp {Γ} {Δ} {Θ} {A = A} σ t p τ ∙ pair-guard-independent {Γ} {Θ} {A = A}
    (comp {Γ} {Δ} {Θ} σ τ) (subTm {Γ} {Δ} t τ)
    (pair-comp-type {Γ} {Δ} {Θ} {A = A} σ t p τ) q

variable-code : {Γ : Con} {r : Nat} (A : Ty Γ r) → I.body (q {Γ} A) ≡ var fzero
variable-code {Γ} A = refl

singleton-code : S.sub-images
  (single {ε} (universe {ε} zero) (univ {ε} 7 , univ-type {ε} 7)) fzero ≡ U 7
singleton-code = refl
