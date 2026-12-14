{-# OPTIONS --cubical --safe --guardedness #-}
module NormalizedCanonicalWitnesses where

-- Deterministic certificates for the existing dependent normal carriers.
-- This solves a witness-history component of goal 2, not its direct
-- binder-free normalizer: the decision procedures still use native syntax.
open import PTSPrelude
open import BoundedReduction using (Normal; normal?; U; lam; var; fzero; fsuc)
open import NativeTyping
import NativeBidirectional as Check
import NormalizedInference as Inference
import NormalizedFamilies as Family
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.Data.Empty using (rec; isProp⊥)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁)
import Cubical.HITs.PropositionalTruncation as PT

-- A decision's positive witness replaces the supplied history. On concrete
-- accepted inputs this clause computes without inspecting that history.
choose : {A : Set} → Dec A → ∥ A ∥₁ → A
choose (yes a) _ = a
choose (no bad) p = rec (PT.rec isProp⊥ bad p)

choose-independent : {A : Set} (d : Dec A) (p q : ∥ A ∥₁)
  → choose d p ≡ choose d q
choose-independent (yes a) p q = refl
choose-independent (no bad) p q = rec (PT.rec isProp⊥ bad p)

private
  variable
    n : Nat
    Γ : Context n
    A : Term n

canonical-wf : (Γ : Context n) → WellFormed Γ → WellFormed Γ
canonical-wf Γ wf = choose (Check.wellformed? Γ) ∣ wf ∣₁

repack : WellFormed Γ → Inference.Tm Γ → Inference.Tm Γ
repack {Γ = Γ} wf t = Inference.normal-term (Inference.body t)
  (choose (normal? (Inference.body t)) ∣ Inference.body-normal t ∣₁)
  ∣ choose (Check.infer? (canonical-wf Γ wf) (Inference.body t))
      (Inference.typable t) ∣₁

repack-body : (wf : WellFormed Γ) (t : Inference.Tm Γ)
  → Inference.body (repack wf t) ≡ Inference.body t
repack-body wf t = refl

repack-path : (wf : WellFormed Γ) (t : Inference.Tm Γ) → repack wf t ≡ t
repack-path wf t = Inference.tm-path refl

-- The general theorem concerns paths; the closed regressions below establish
-- the stronger computational property for explicitly differing histories.
repack-independent : (wf wf′ : WellFormed Γ) (t u : Inference.Tm Γ)
  → Inference.body t ≡ Inference.body u → repack wf t ≡ repack wf′ u
repack-independent wf wf′ t u p = Inference.tm-path p

repack-idempotent : (wf : WellFormed Γ) (t : Inference.Tm Γ)
  → repack wf (repack wf t) ≡ repack wf t
repack-idempotent wf t = Inference.tm-path refl

repackAt : WellFormed Γ → Family.NfAt Γ A → Family.NfAt Γ A
repackAt {Γ = Γ} {A} wf t = Family.normal-at (Family.term t)
  (choose (normal? (Family.term t)) ∣ Family.normal t ∣₁)
  ∣ choose (Check.check (canonical-wf Γ wf) (Family.term t) A)
      (Family.typed t) ∣₁

repackAt-body : (wf : WellFormed Γ) (t : Family.NfAt Γ A)
  → Family.term (repackAt wf t) ≡ Family.term t
repackAt-body wf t = refl

repackAt-path : (wf : WellFormed Γ) (t : Family.NfAt Γ A)
  → repackAt wf t ≡ t
repackAt-path wf t = Family.nf-path refl

repackAt-independent : (wf wf′ : WellFormed Γ) (t u : Family.NfAt Γ A)
  → Family.term t ≡ Family.term u → repackAt wf t ≡ repackAt wf′ u
repackAt-independent wf wf′ t u p = Family.nf-path p

-- Tests compare entire proof-bearing values, not just their code projections.
sort-direct sort-converted : Family.TyNF empty zero
sort-direct = Family.normal-at (U 7) tt ∣ universe 7 ∣₁
sort-converted = Family.normal-at (U 7) tt
  ∣ conversion (universe 7) (universe zero) beta-refl ∣₁

sort-histories-compute : repackAt wf-empty sort-direct ≡ repackAt wf-empty sort-converted
sort-histories-compute = refl

sort-term-histories-compute : repack wf-empty (Inference.from-normal sort-direct)
  ≡ repack wf-empty (Inference.from-normal sort-converted)
sort-term-histories-compute = refl

sort-idempotence-computes : repack wf-empty (repack wf-empty (Inference.from-normal sort-converted))
  ≡ repack wf-empty (Inference.from-normal sort-converted)
sort-idempotence-computes = refl

poly-body : Term zero
poly-body = lam (U zero) (lam (var fzero) (var fzero))

poly-typed : Typ empty poly-body
  (BoundedReduction.pi (U zero) (BoundedReduction.pi (var fzero) (var (fsuc fzero))))
poly-typed = abstraction (universe zero)
  (abstraction (lookup-var fzero) (lookup-var fzero))

poly-type-sorted : Typ empty
  (BoundedReduction.pi (U zero) (BoundedReduction.pi (var fzero) (var (fsuc fzero))))
  (U 1)
poly-type-sorted = product (universe zero)
  (product (lookup-var fzero) (lookup-var (fsuc fzero)))

poly-direct poly-converted : Inference.Tm empty
poly-direct = Inference.normal-term poly-body (tt , tt , tt) ∣ _ , poly-typed ∣₁
poly-converted = Inference.normal-term poly-body (tt , tt , tt)
  ∣ _ , conversion poly-typed poly-type-sorted beta-refl ∣₁

polymorphic-histories-compute : repack wf-empty poly-direct ≡ repack wf-empty poly-converted
polymorphic-histories-compute = refl

polymorphic-classifier-histories-compute :
  _≡_ {A = Σ Nat (λ _ → Term zero)}
  (Inference.rankOf wf-empty (repack wf-empty poly-direct) ,
   Inference.tyOf wf-empty (repack wf-empty poly-direct))
  (Inference.rankOf wf-empty (repack wf-empty poly-converted) ,
     Inference.tyOf wf-empty (repack wf-empty poly-converted))
polymorphic-classifier-histories-compute = refl

context-direct context-converted : WellFormed (extend empty (U zero))
context-direct = wf-extend wf-empty (universe zero)
context-converted = wf-extend wf-empty
  (conversion (universe zero) (universe zero) beta-refl)

context-variable : Inference.Tm (extend empty (U zero))
context-variable = Inference.normal-term (var fzero) tt ∣ _ , lookup-var fzero ∣₁

context-histories-compute : repack context-direct context-variable
  ≡ repack context-converted context-variable
context-histories-compute = refl
