{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryLogical where

-- Constructive instantiation of the literal QIIRT's K and product atoms.
-- Inputs carry only their ordinary types; all computational guards are derived.
open import PTSPrelude
open import StrongCombinatory
open import SCoherence using (pair-cong; wk-pair; weakenPiU; variableAt)
open import CombinatoryApplication using (q-pair; lift-pair)
open import Cubical.Foundations.Prelude using (isProp→PathP)
open import Cubical.Data.Sigma using (Σ≡Prop)

private
  variable
    Γ Δ : Con
    a b r : Nat

El-cong : (r : Nat) {t u : Tm Γ} (p : t ≡ u)
  (h : tyOf t ≡ (zero , U r)) (k : tyOf u ≡ (zero , U r))
  → El r t h ≡ El r u k
El-cong r p h k i = El r (p i)
  (isProp→PathP (λ j → rankedSet (tyOf (p j)) (zero , U r)) h k i)

weaken-pair : (A : Ty Δ a) (B : Ty Δ b) (σ : Sub Γ Δ) (t : Tm Γ)
  (p : tyOf t ≡ (b , subTy B σ))
  → subTy (subTy A (wk B)) (pair σ t p) ≡ subTy A σ
weaken-pair A B σ t p = ty-comp A (wk B) (pair σ t p)
  ∙ cong (subTy A) (wk-pair σ t p)

decode-variable : (r : Nat) (σ : Sub Γ Δ) (t : Tm Γ)
  (p : tyOf t ≡ (zero , subTy (U r) σ))
  (pt : tyOf t ≡ (zero , U r))
  → subTy (varEl {Γ = Δ} r) (pair σ t p) ≡ El r t pt
decode-variable r σ t p pt = El-sub r (q (U r)) (varUType r)
  (pair σ t p) (cong tyOf (q-pair σ t p) ∙ pt)
  ∙ El-cong r (q-pair σ t p) _ pt

argument-guard : (A : Ty Γ a) (t : Tm Γ)
  → tyOf t ≡ (a , A) → tyOf t ≡ (a , subTy A id)
argument-guard {a = a} A t p = p ∙ λ i → a , sym (ty-id A) i

-- Application of an instantiated telescope has the type of its extended
-- substitution. This avoids requiring callers to solve normalization paths.
instantiateAp : (σ : Sub Γ Δ) (A : Ty Δ a) (B : Ty (ext Δ A) b)
  (f x : Tm Γ)
  → tyOf f ≡ (max (suc a) b , subTy (Pi A B) σ)
  → tyOf x ≡ (a , subTy A σ) → Ap f x
instantiateAp {a = a} {b = b} σ A B f x pf px =
  ap a b (subTy A σ) (subTy B (lift σ A))
    (pf ∙ λ i → max (suc a) b , Pi-sub A B σ i)
    (argument-guard (subTy A σ) x px)

instantiate-type : (σ : Sub Γ Δ) (A : Ty Δ a) (B : Ty (ext Δ A) b)
  (f x : Tm Γ)
  (pf : tyOf f ≡ (max (suc a) b , subTy (Pi A B) σ))
  (px : tyOf x ≡ (a , subTy A σ))
  → apTy (instantiateAp σ A B f x pf px) ≡ (b , subTy B (pair σ x px))
instantiate-type {a = a} {b = b} σ A B f x pf px = λ i → b ,
  (ty-comp B (lift σ A) (single (subTy A σ) x px′)
    ∙ cong (subTy B)
      (lift-pair A σ id x px′ ∙ pair-cong (id-right σ) refl _ px)) i
  where
  px′ = argument-guard (subTy A σ) x px

universe-guard : (r : Nat) (σ : Sub Γ Δ) (t : Tm Γ)
  → tyOf t ≡ (zero , U r) → tyOf t ≡ (zero , subTy (U r) σ)
universe-guard r σ t p = p ∙ λ i → zero , sym (U-sub r σ) i

module KPrefix {Γ : Con} (a b : Nat) (A B x : Tm Γ)
  (pA : tyOf A ≡ (zero , U a)) (pB : tyOf B ≡ (zero , U b))
  (px : tyOf x ≡ (a , El a A pA)) where

  private
    ΓA = ext empty (U a)
    ΓAB = ext ΓA (U b)
    A₁ : Ty ΓAB a
    A₁ = subTy (varEl a) (wk (U b))
    B₂ : Ty (ext ΓAB A₁) b
    B₂ = subTy (varEl b) (wk A₁)
    A₂ : Ty (ext ΓAB A₁) a
    A₂ = subTy A₁ (wk A₁)
    A₃ : Ty (ext (ext ΓAB A₁) B₂) a
    A₃ = subTy A₂ (wk B₂)
    tailB = Pi A₁ (Pi B₂ A₃)
    tailA = Pi (U b) tailB
    h : Tm Γ
    h = subTm (K-atom a b) eps
    pa = universe-guard a eps A pA
    σA = pair eps A pa
    pb = universe-guard b σA B pB
    σAB = pair σA B pb

    A-at : subTy A₁ σAB ≡ El a A pA
    A-at = weaken-pair (varEl a) (U b) σA B pb
      ∙ decode-variable a eps A pa pA

    px′ : tyOf x ≡ (a , subTy A₁ σAB)
    px′ = px ∙ λ i → a , sym A-at i
    σx = pair σAB x px′

    B-at : subTy B₂ σx ≡ El b B pB
    B-at = weaken-pair (varEl b) A₁ σAB x px′
      ∙ decode-variable b σA B pb pB

    A₂-at : subTy A₂ σx ≡ El a A pA
    A₂-at = weaken-pair A₁ A₁ σAB x px′ ∙ A-at

    C = subTy B₂ σx
    τ = comp σx (wk C)
    codomain-at : subTy A₃ (lift σx B₂) ≡ subTy (subTy A₂ σx) (wk C)
    codomain-at = weaken-pair A₂ B₂ τ (q C) (liftType σx B₂)
      ∙ sym (ty-comp A₂ σx (wk C))

  dA : Ap h A
  dA = instantiateAp eps (U a) tailA h A refl pa

  private
    pfB = instantiate-type eps (U a) tailA h A refl pa

  dB : Ap (runAp dA) B
  dB = instantiateAp σA (U b) tailB (runAp dA) B pfB pb

  private
    pfx = instantiate-type σA (U b) tailB (runAp dA) B pfB pb

  dx : Ap (runAp dB) x
  dx = instantiateAp σAB A₁ (Pi B₂ A₃) (runAp dB) x pfx px′

  private
    pfy = instantiate-type σAB A₁ (Pi B₂ A₃) (runAp dB) x pfx px′

  constant-type : apTy dx ≡
    (max (suc b) a , Pi (El b B pB) (subTy (El a A pA) (wk (El b B pB))))
  constant-type = pfy
    ∙ (λ i → max (suc b) a , Pi-sub B₂ A₃ σx i)
    ∙ (λ i → max (suc b) a , Pi C (codomain-at i))
    ∙ (λ i → max (suc b) a , Pi (B-at i) (subTy (A₂-at i) (wk (B-at i))))

  constant : TmAt Γ (Pi (El b B pB) (subTy (El a A pA) (wk (El b B pB))))
  constant = runAp dx , constant-type

  module Finish (y : Tm Γ) (py : tyOf y ≡ (b , El b B pB)) where
    private
      py′ : tyOf y ≡ (b , subTy B₂ σx)
      py′ = py ∙ λ i → b , sym B-at i
      σy = pair σx y py′

      result-type-path : subTy A₃ σy ≡ El a A pA
      result-type-path = weaken-pair A₂ B₂ σx y py′ ∙ A₂-at

    dy : Ap (runAp dx) y
    dy = instantiateAp σx B₂ A₃ (runAp dx) y pfy py′

    result-type : apTy dy ≡ (a , El a A pA)
    result-type = instantiate-type σx B₂ A₃ (runAp dx) y pfy py′
      ∙ λ i → a , result-type-path i

    result : TmAt Γ (El a A pA)
    result = runAp dy , result-type

    computes : fst result ≡ x
    computes = beta-K a b (step (step done A dA) B dB) x y dx dy
      (result-type ∙ sym px)

    computes-typed : result ≡ (x , px)
    computes-typed = Σ≡Prop (λ t → rankedSet (tyOf t) (a , El a A pA)) computes

-- Preserve the saturated public API while sharing its partial spine.
module KInstance {Γ : Con} (a b : Nat) (A B x y : Tm Γ)
  (pA : tyOf A ≡ (zero , U a)) (pB : tyOf B ≡ (zero , U b))
  (px : tyOf x ≡ (a , El a A pA)) (py : tyOf y ≡ (b , El b B pB)) where
  private module Prefix = KPrefix a b A B x pA pB px
  open Prefix public using (dA; dB; dx)
  open Prefix.Finish y py public

module PInstance {Γ : Con} (a b : Nat) (A B : Tm Γ)
  (pA : tyOf A ≡ (zero , U a))
  (pB : tyOf B ≡ (suc a , Pi (El a A pA) (U b))) where

  private
    ΓA = ext empty (U a)
    arity = max (suc a) b
    family : Ty ΓA (suc a)
    family = Pi (varEl a) (U b)
    h : Tm Γ
    h = subTm (P a b) eps
    pa = universe-guard a eps A pA
    σA = pair eps A pa

    family-at : subTy family σA ≡ Pi (El a A pA) (U b)
    family-at = Pi-sub (varEl a) (U b) σA
      ∙ cong (Pi (subTy (varEl a) σA)) (U-sub b (lift σA (varEl a)))
      ∙ cong (λ X → Pi X (U b)) (decode-variable a eps A pa pA)

    pb : tyOf B ≡ (suc a , subTy family σA)
    pb = pB ∙ λ i → suc a , sym family-at i

  dA : Ap h A
  dA = instantiateAp eps (U a) (Pi family (U arity)) h A refl pa

  private
    pfB = instantiate-type eps (U a) (Pi family (U arity)) h A refl pa

  dB : Ap (runAp dA) B
  dB = instantiateAp σA family (U arity) (runAp dA) B pfB pb

  result-type : apTy dB ≡ (zero , U arity)
  result-type = instantiate-type σA family (U arity) (runAp dA) B pfB pb
    ∙ λ i → zero , U-sub arity (pair σA B pb) i

  result : TmAt Γ (U arity)
  result = runAp dB , result-type

  private
    domain = El a A pA
    argument = q domain
    liftedDomain = subTy domain (wk domain)
    weakened = weakenPiU (wk domain) domain b (B , pB)

  dBx : Ap (subTm B (wk domain)) argument
  dBx = makeAp liftedDomain (U b) (snd weakened) (snd (variableAt domain))

  family-type : apTy dBx ≡ (zero , U b)
  family-type = λ i → zero , U-sub b
    (single liftedDomain argument (Ap.argumentType dBx)) i

  computes : ElApp dB arity result-type ≡ Pi domain (ElApp dBx b family-type)
  computes = beta-P a b A B dA dB pA dBx family-type result-type

-- BEGINLOGICALINTERFACE
applyK : (a b : Nat) (A : TmAt Γ (U a)) (B : TmAt Γ (U b))
  → TmAt Γ (El a (fst A) (snd A)) → TmAt Γ (El b (fst B) (snd B))
  → TmAt Γ (El a (fst A) (snd A))
applyK a b (A , pA) (B , pB) (x , px) (y , py) =
  KInstance.result a b A B x y pA pB px py

applyK-beta : (a b : Nat) (A : TmAt Γ (U a)) (B : TmAt Γ (U b))
  (x : TmAt Γ (El a (fst A) (snd A))) (y : TmAt Γ (El b (fst B) (snd B)))
  → applyK a b A B x y ≡ x
applyK-beta a b (A , pA) (B , pB) (x , px) (y , py) =
  KInstance.computes-typed a b A B x y pA pB px py

applyP : (a b : Nat) (A : TmAt Γ (U a))
  → TmAt Γ (Pi (El a (fst A) (snd A)) (U b))
  → TmAt Γ (U (max (suc a) b))
applyP a b (A , pA) (B , pB) = PInstance.result a b A B pA pB

productFamily : (a b : Nat) (A : TmAt Γ (U a))
  → TmAt Γ (Pi (El a (fst A) (snd A)) (U b))
  → Ty (ext Γ (El a (fst A) (snd A))) b
productFamily a b (A , pA) (B , pB) = ElApp
  (PInstance.dBx a b A B pA pB) b (PInstance.family-type a b A B pA pB)

applyP-beta : (a b : Nat) (A : TmAt Γ (U a))
  (B : TmAt Γ (Pi (El a (fst A) (snd A)) (U b)))
  → El (max (suc a) b) (fst (applyP a b A B)) (snd (applyP a b A B))
    ≡ Pi (El a (fst A) (snd A)) (productFamily a b A B)
applyP-beta a b (A , pA) (B , pB) = PInstance.computes a b A B pA pB
-- ENDLOGICALINTERFACE
