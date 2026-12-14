{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCatalogueLogical where

-- Ordinary typed interfaces to the four retained catalogue families.
-- Every application guard is derived from the fixed source atom's type.
open import PTSPrelude
open import StrongCombinatory
open import CombinatoryLogical
  using (instantiateAp; instantiate-type; universe-guard; decode-variable; weaken-pair)
open import CombinatoryTypeCodes

private
  variable Γ : Con

module I1Instance {Γ : Con} (a : Nat) (A : Tm Γ)
  (pA : tyOf A ≡ (zero , U a)) where
  private
    D = varEl {Γ = empty} a
    E = subTy D (wk D)
    pa : tyOf A ≡ (zero , subTy (U a) (eps {Γ = Γ}))
    pa = universe-guard a eps A pA
    σ = pair eps A pa
    D′ = subTy D σ
    h : Tm Γ
    h = subTm (I1 a) eps
    pd : D′ ≡ El a A pA
    pd = decode-variable a eps A pa pA
    pe : subTy E (lift σ D) ≡ subTy D′ (wk D′)
    pe = weaken-pair D D (comp σ (wk D′)) (q D′) (liftType σ D)
      ∙ sym (ty-comp D σ (wk D′))

  dA : Ap h A
  dA = instantiateAp eps (U a) (Pi D E) h A refl pa

  result-type : apTy dA ≡
    (max (suc a) a , Pi (El a A pA) (subTy (El a A pA) (wk (El a A pA))))
  result-type = instantiate-type eps (U a) (Pi D E) h A refl pa
    ∙ (λ i → max (suc a) a , Pi-sub D E σ i)
    ∙ (λ i → max (suc a) a , Pi D′ (pe i))
    ∙ (λ i → max (suc a) a , Pi (pd i) (subTy (pd i) (wk (pd i))))

  result : TmAt Γ (Pi (El a A pA) (subTy (El a A pA) (wk (El a A pA))))
  result = runAp dA , result-type

  computes : (x : Tm Γ) (dx : Ap (fst result) x)
    → apTy dx ≡ tyOf x → runAp dx ≡ x
  computes x dx = beta-I1 a (step done A dA) x dx

module I6Instance {Γ : Con} (a b : Nat) (A : Tm Γ)
  (pA : tyOf A ≡ (zero , U a)) where
  private
    h : Tm Γ
    h = subTm (I6 a b) eps
    pa : tyOf A ≡ (zero , subTy (U a) (eps {Γ = Γ}))
    pa = universe-guard a eps A pA
  dA : Ap h A
  dA = instantiateAp eps (U a) (U (suc a)) h A refl pa
  result-type : apTy dA ≡ (zero , U (suc a))
  result-type = instantiate-type eps (U a) (U (suc a)) h A refl pa
    ∙ λ i → zero , U-sub (suc a) (pair eps A pa) i
  result : TmAt Γ (U (suc a))
  result = runAp dA , result-type
  computes : El (suc a) (fst result) (snd result) ≡ Pi (El a A pA) (U b)
  computes = beta-I6 a b A dA pA result-type

module I7Instance {Γ : Con} (a b : Nat) (A : Tm Γ)
  (pA : tyOf A ≡ (zero , U a)) where
  private
    D = varEl {Γ = empty} a
    pa : tyOf A ≡ (zero , subTy (U a) (eps {Γ = Γ}))
    pa = universe-guard a eps A pA
    σ = pair eps A pa
    h : Tm Γ
    h = subTm (I7 a b) eps
  dA : Ap h A
  dA = instantiateAp eps (U a) (Pi D (U zero)) h A refl pa
  result-type : apTy dA ≡ (suc a , Pi (El a A pA) (U zero))
  result-type = instantiate-type eps (U a) (Pi D (U zero)) h A refl pa
    ∙ (λ i → suc a , Pi-sub D (U zero) σ i)
    ∙ (λ i → suc a , Pi (subTy D σ) (U-sub zero (lift σ D) i))
    ∙ (λ i → suc a , Pi (decode-variable a eps A pa pA i) (U zero))
  result : TmAt Γ (Pi (El a A pA) (U zero))
  result = runAp dA , result-type
  computes : (x : Tm Γ) (dx : Ap (fst result) x)
    → apTy dx ≡ tyOf (univ b) → runAp dx ≡ univ b
  computes x dx = beta-I7 a b (step done A dA) x dx

module P3Instance {Γ : Con} (a b c : Nat) (A : Tm Γ)
  (pA : tyOf A ≡ (zero , U a)) where
  private
    h : Tm Γ
    h = subTm (P3 a b c) eps
    pa : tyOf A ≡ (zero , subTy (U a) (eps {Γ = Γ}))
    pa = universe-guard a eps A pA
  dA : Ap h A
  dA = instantiateAp eps (U a) (U (suc (suc a))) h A refl pa
  result-type : apTy dA ≡ (zero , U (suc (suc a)))
  result-type = instantiate-type eps (U a) (U (suc (suc a))) h A refl pa
    ∙ λ i → zero , U-sub (suc (suc a)) (pair eps A pa) i
  result : TmAt Γ (U (suc (suc a)))
  result = runAp dA , result-type
  computes : El (suc (suc a)) (fst result) (snd result)
    ≡ Pi (Pi (El a A pA) (U b)) (U c)
  computes = beta-P3 a b c A dA pA result-type

universe-family-code : (a b : Nat) (A : TmAt Γ (U a))
  → TypeCode (Pi (El a (fst A) (snd A)) (U b))
universe-family-code a b (A , pA) = encoded
  (fst (I6Instance.result a b A pA)) (snd (I6Instance.result a b A pA))
  (I6Instance.computes a b A pA)
