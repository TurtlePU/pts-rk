{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryConstant where

-- The constant branch of dependent bracket abstraction. The discarded
-- argument need not be inhabited; the output is the three-argument K spine.
open import PTSPrelude
open import StrongCombinatory
open import CombinatoryLogical
  using (weaken-pair; argument-guard; El-cong; productFamily)
import CombinatoryLogical as CL
open import CombinatoryApplication using (mapAp; app-natural)
open import CombinatoryTransport using (mapSpine-along; retargetAp; runAp-cong)
open import CombinatoryTypeCodes
open import SCoherence using (castAt)

private
  variable
    Γ : Con
    a b : Nat

-- This spine lemma stays abstract so application does not unfold the
-- coherence proofs of each instantiated telescope.
abstract
  K-reindexed-beta : {Γ Δ : Con} (a b : Nat)
    (sp : Spine (subTm (K-atom a b) (eps {Γ = Γ})) 2)
    (x : Tm Γ) (dx : Ap (run sp) x) (τ : Sub Δ Γ) {y : Tm Δ}
    (e : Ap (subTm (runAp dx) τ) y)
    → apTy e ≡ tyOf (subTm x τ) → runAp e ≡ subTm x τ
  K-reindexed-beta a b sp x dx τ {y} e he with mapSpine-along sp τ
    (tm-comp (K-atom a b) eps τ ∙ cong (subTm (K-atom a b)) (eta-empty (comp eps τ)))
  ... | sp′ , p = ep ∙ beta-K a b sp′ (subTm x τ) y d e′
      (sym (cong tyOf ep) ∙ he)
    where
    d : Ap (run sp′) (subTm x τ)
    d = retargetAp (mapAp dx τ) p refl
    dp : subTm (runAp dx) τ ≡ runAp d
    dp = app-natural dx τ ∙ runAp-cong (mapAp dx τ) d p refl refl
    e′ : Ap (runAp d) y
    e′ = retargetAp e dp refl
    ep : runAp e ≡ runAp e′
    ep = runAp-cong e e′ dp refl refl

module Constant {Γ : Con} (a b : Nat) (A B x : Tm Γ)
  (pA : tyOf A ≡ (zero , U a)) (pB : tyOf B ≡ (zero , U b))
  (px : tyOf x ≡ (a , El a A pA)) where

  open CL.KPrefix a b A B x pA pB px public
    using (dA; dB; dx) renaming (constant to result; constant-type to result-type)

  application : (y : TmAt Γ (El b B pB)) → Ap (fst result) (fst y)
  application (y , py) = makeAp (El b B pB)
    (subTy (El a A pA) (wk (El b B pB))) result-type py

  application-type : (y : TmAt Γ (El b B pB))
    → apTy (application y) ≡ (a , El a A pA)
  application-type (y , py) = λ i → a ,
    (weaken-pair (El a A pA) (El b B pB) id y
      (argument-guard (El b B pB) y py) ∙ ty-id (El a A pA)) i

  computes : (y : TmAt Γ (El b B pB))
    → runAp (application y) ≡ x
  computes (y , py) = beta-K a b (step (step done A dA) B dB)
    x y dx (application (y , py)) (application-type (y , py) ∙ sym px)

  computes-reindexed : {Δ : Con} (τ : Sub Δ Γ) {y : Tm Δ}
    (e : Ap (subTm (fst result) τ) y)
    → apTy e ≡ tyOf (subTm x τ) → runAp e ≡ subTm x τ
  computes-reindexed τ e he = K-reindexed-beta a b
    (step (step done A dA) B dB) x dx τ e he

constant : {A : Ty Γ a} {B : Ty Γ b}
  → TypeCode A → TypeCode B → TmAt Γ A
  → TmAt Γ (Pi B (subTy A (wk B)))
constant {a = a} {b = b} (encoded A pA eA) (encoded B pB eB) (x , px) =
  castAt (λ i → Pi (eB i) (subTy (eA i) (wk (eB i))))
    (Constant.result a b A B x pA pB (px ∙ λ i → a , sym eA i))

-- A constant type family is compiled rather than supplied as a premise.
module ConstantFamily {Γ : Con} (a b : Nat)
  (A : TmAt Γ (U a)) (B : TmAt Γ (U b)) where
  private
    D = El a (fst A) (snd A)
    pB : tyOf (fst B) ≡ (zero , El zero (univ b) (univType b))
    pB = snd B ∙ λ i → zero , sym (El-univ b) i
    module C = Constant zero a (univ b) (fst A) (fst B)
      (univType b) (snd A) pB

  family : TmAt Γ (Pi D (U b))
  family = castAt (cong (Pi D)
    (cong (λ T → subTy T (wk D)) (El-univ b) ∙ U-sub b (wk D))) C.result

  computes : productFamily a b A family ≡ subTy (El b (fst B) (snd B)) (wk D)
  computes = El-cong b (C.computes-reindexed (wk D) e (he ∙ sym hw)) he hw
    ∙ sym (El-sub b (fst B) (snd B) (wk D) hw)
    where
    module P = CL.PInstance a b (fst A) (fst family) (snd A) (snd family)
    e = P.dBx
    he = P.family-type
    hw : tyOf (subTm (fst B) (wk D)) ≡ (zero , U b)
    hw = cong (λ X → subRanked X (wk D)) (snd B) ∙ λ i → zero , U-sub b (wk D) i

arrow-code : {A : Ty Γ a} {B : Ty Γ b}
  → TypeCode A → TypeCode B → TypeCode (Pi A (subTy B (wk A)))
arrow-code {a = a} {b = b} (encoded A pA eA) (encoded B pB eB) =
  transport-code
    (cong (Pi (El a A pA)) (ConstantFamily.computes a b (A , pA) (B , pB))
      ∙ λ i → Pi (eA i) (subTy (eB i) (wk (eA i))))
    (product-code (A , pA) (ConstantFamily.family a b (A , pA) (B , pB)))
