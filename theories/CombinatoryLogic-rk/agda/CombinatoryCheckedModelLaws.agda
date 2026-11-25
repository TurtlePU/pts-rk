{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCheckedModelLaws where

-- Laws of the direct normal algebra. Native beta is used only in these
-- proofs to compare already constructed canonical outputs.
open import PTSPrelude
open import CombinatoryCheckedNormal
open import CombinatoryCheckedSubstitutions using (Sub)
import CombinatoryCheckedOperations as Op
import CombinatoryCheckedConversion as Read
import CombinatoryCheckedReindexing as Action
import CombinatoryCheckedEquality as Equality
import CombinatoryCheckedOperationSemantics as Sem
import CombinatoryCheckedSubstitutionSemantics as SubSem
import NativeTyping as Native
import NativeAlgebra as Algebra
import NativeConfluence as Confluence
import NativeInversion as Inversion
import BoundedReduction as Raw
private variable n m a b r : Nat

abstract
  universe-sub : {Γ : Con n} {Δ : Con m} (σ : Sub Γ Δ) (i : Nat)
    → Action.reindex-type σ (Op.universe Δ i) ≡ Op.universe Γ i
  universe-sub {Γ = Γ} {Δ} σ i = Equality.type-beta
    (Native.beta-trans (SubSem.type-action σ (Op.universe Δ i))
      (Inversion.beta-path (cong (Raw.replace (SubSem.values σ)) (Sem.universe Δ i) ∙ sym (Sem.universe Γ i))))

  code-sub : {Γ : Con n} {Δ : Con m} (σ : Sub Γ Δ) (A : Ty Δ r)
    → PathP (λ i → Tm (universe-sub σ r i))
      (Action.reindex-term σ (Op.as-term Δ A)) (Op.as-term Γ (Action.reindex-type σ A))
  code-sub {Γ = Γ} {Δ} σ A = Equality.term-path-over (universe-sub σ _)
    (Equality.term-code-beta (Action.reindex-term σ (Op.as-term Δ A)) (Op.as-term Γ (Action.reindex-type σ A))
      (Native.beta-trans (SubSem.term-action σ (Op.as-term Δ A))
        (Native.beta-trans (Inversion.beta-path (cong (Raw.replace (SubSem.values σ)) (Sem.as-term Δ A)))
          (Native.beta-trans (Native.beta-sym (SubSem.type-action σ A))
            (Inversion.beta-path (sym (Sem.as-term Γ (Action.reindex-type σ A))))))))

  product-sub : {Γ : Con n} {Δ : Con m} (σ : Sub Γ Δ) (A : Ty Δ a) (B : Ty (Op.extension Δ A) b)
    → Action.reindex-type σ (Op.product Δ A B)
      ≡ Op.product Γ (Action.reindex-type σ A) (Action.reindex-type (SubSem.Lift.output σ A) B)
  product-sub {Γ = Γ} {Δ} σ A B = Equality.type-beta
    (Native.beta-trans (SubSem.type-action σ (Op.product Δ A B))
      (Native.beta-trans (Inversion.beta-path (cong (Raw.replace (SubSem.values σ)) (Sem.product Δ A B)))
        (Native.beta-trans
          (Algebra.beta-pi (Native.beta-sym (SubSem.type-action σ A))
            (Native.beta-sym (Native.beta-trans (SubSem.type-action (SubSem.Lift.output σ A) B)
              (Algebra.beta-replace-images _ _ (SubSem.Lift.agrees σ A) (Read.read-type B)))))
          (Inversion.beta-path (sym (Sem.product Γ (Action.reindex-type σ A)
            (Action.reindex-type (SubSem.Lift.output σ A) B)))))))

  function-sub : {Γ : Con n} {Δ : Con m} (σ : Sub Γ Δ) (A : Ty Δ a)
    {B : Ty (Op.extension Δ A) b} (t : Tm B)
    → PathP (λ i → Tm (product-sub σ A B i))
      (Action.reindex-term σ (Op.function Δ A t))
      (Op.function Γ (Action.reindex-type σ A) (Action.reindex-term (SubSem.Lift.output σ A) t))
  function-sub {Γ = Γ} {Δ} σ A {B} t = Equality.term-path-over (product-sub σ A B)
    (Equality.term-code-beta (Action.reindex-term σ (Op.function Δ A t))
      (Op.function Γ (Action.reindex-type σ A) (Action.reindex-term (SubSem.Lift.output σ A) t))
      (Native.beta-trans (SubSem.term-action σ (Op.function Δ A t))
        (Native.beta-trans (Inversion.beta-path (cong (Raw.replace (SubSem.values σ)) (Sem.function Δ A t)))
          (Native.beta-trans
            (Algebra.beta-lam (Native.beta-sym (SubSem.type-action σ A))
              (Native.beta-sym (Native.beta-trans (SubSem.term-action (SubSem.Lift.output σ A) t)
                (Algebra.beta-replace-images _ _ (SubSem.Lift.agrees σ A) (Read.read-term t)))))
            (Inversion.beta-path (sym (Sem.function Γ (Action.reindex-type σ A)
              (Action.reindex-term (SubSem.Lift.output σ A) t))))))))

  instantiate-single : (Γ : Con n) (A : Ty Γ a) (B : Ty (Op.extension Γ A) b) (x : Tm A)
    → Op.instantiate Γ A B x ≡ Action.reindex-type (SubSem.Singleton.output Γ A x) B
  instantiate-single Γ A B x = Equality.type-beta
    (Native.beta-trans (Native.beta-sym (Confluence.steps-beta (Sem.Instantiation.forward Γ A B x)))
      (Native.beta-trans
        (Inversion.beta-path (cong (λ σ → Raw.replace σ (Read.read-type B)) (sym (SubSem.Singleton.agrees Γ A x))))
        (Native.beta-sym (SubSem.type-action (SubSem.Singleton.output Γ A x) B))))

  beta : (Γ : Con n) (A : Ty Γ a) {B : Ty (Op.extension Γ A) b} (t : Tm B) (x : Tm A)
    → PathP (λ i → Tm (instantiate-single Γ A B x i))
      (Op.application Γ A B (Op.function Γ A t) x)
      (Action.reindex-term (SubSem.Singleton.output Γ A x) t)
  beta Γ A {B} t x = Equality.term-path-over (instantiate-single Γ A B x)
    (Equality.term-code-beta (Op.application Γ A B (Op.function Γ A t) x)
      (Action.reindex-term (SubSem.Singleton.output Γ A x) t)
      (Native.beta-trans (Native.beta-sym (Confluence.steps-beta (Sem.Application.forward Γ A B (Op.function Γ A t) x)))
        (Native.beta-trans (Inversion.beta-path (cong (λ f → Raw.app f (Read.read-term x)) (Sem.function Γ A t)))
          (Native.beta-trans (Native.beta-step Raw.beta)
            (Native.beta-trans
              (Inversion.beta-path (cong (λ σ → Raw.replace σ (Read.read-term t)) (sym (SubSem.Singleton.agrees Γ A x))))
              (Native.beta-sym (SubSem.term-action (SubSem.Singleton.output Γ A x) t)))))))

-- Universe decoding commutes with substitution after the already proved
-- universe index path. The conversion preserves the whole subject program.
decoded-input : {Γ : Con n} {Δ : Con m} (σ : Sub Γ Δ) (r : Nat) → Tm (Op.universe Δ r) → Tm (Op.universe Γ r)
decoded-input {Γ = Γ} {Δ} σ r t = Read.convert {A = Action.reindex-type σ (Op.universe Δ r)} (Op.universe Γ r)
  (Inversion.beta-path (cong Read.read-type (universe-sub σ r))) (Action.reindex-term σ t)

abstract
  decode-sub : {Γ : Con n} {Δ : Con m} (σ : Sub Γ Δ) (r : Nat) (t : Tm (Op.universe Δ r))
    → Action.reindex-type σ (Op.as-type Δ r t) ≡ Op.as-type Γ r (decoded-input σ r t)
  decode-sub {Γ = Γ} {Δ} σ r t = Equality.type-beta
    (Native.beta-trans (SubSem.type-action σ (Op.as-type Δ r t))
      (Native.beta-trans (Inversion.beta-path (cong (Raw.replace (SubSem.values σ)) (Sem.as-type Δ r t)))
        (Native.beta-trans (Native.beta-sym (SubSem.term-action σ t))
          (Inversion.beta-path (sym (SubSem.conversion (Op.universe Γ r)
            (Inversion.beta-path (cong Read.read-type (universe-sub σ r))) (Action.reindex-term σ t))
            ∙ sym (Sem.as-type Γ r (decoded-input σ r t)))))))

module ApplicationSub {n m a b : Nat} {Γ : Con n} {Δ : Con m}
  (σ : Sub Γ Δ) (A : Ty Δ a) (B : Ty (Op.extension Δ A) b)
  (f : Tm (Op.product Δ A B)) (x : Tm A) where
  domain = Action.reindex-type σ A
  body = Action.reindex-type (SubSem.Lift.output σ A) B
  function : Tm (Op.product Γ domain body)
  function = Read.convert {A = Action.reindex-type σ (Op.product Δ A B)} (Op.product Γ domain body)
    (Inversion.beta-path (cong Read.read-type (product-sub σ A B))) (Action.reindex-term σ f)
  argument = Action.reindex-term σ x

  abstract
    family-agrees : Native.Beta (Read.read-type body) (Raw.replace (Raw.liftSubstitution (SubSem.values σ)) (Read.read-type B))
    family-agrees = Native.beta-trans (SubSem.type-action (SubSem.Lift.output σ A) B)
      (Algebra.beta-replace-images _ _ (SubSem.Lift.agrees σ A) (Read.read-type B))

    result-type : Action.reindex-type σ (Op.instantiate Δ A B x) ≡ Op.instantiate Γ domain body argument
    result-type = Equality.type-beta
      (Native.beta-trans (SubSem.type-action σ (Op.instantiate Δ A B x))
        (Native.beta-trans (Algebra.beta-replace (SubSem.values σ)
          (Native.beta-sym (Confluence.steps-beta (Sem.Instantiation.forward Δ A B x))))
          (Native.beta-trans (Inversion.beta-path (Algebra.replace-substitute (SubSem.values σ) (Read.read-type B) (Read.read-term x)))
            (Native.beta-trans (Algebra.beta-replace (Raw.single (Raw.replace (SubSem.values σ) (Read.read-term x)))
              (Native.beta-sym family-agrees))
              (Native.beta-trans (Algebra.beta-substitute-argument (Read.read-type body) (Native.beta-sym (SubSem.term-action σ x)))
                (Confluence.steps-beta (Sem.Instantiation.forward Γ domain body argument)))))))

    naturality : PathP (λ i → Tm (result-type i))
      (Action.reindex-term σ (Op.application Δ A B f x)) (Op.application Γ domain body function argument)
    naturality = Equality.term-path-over result-type
      (Equality.term-code-beta (Action.reindex-term σ (Op.application Δ A B f x))
        (Op.application Γ domain body function argument)
        (Native.beta-trans (SubSem.term-action σ (Op.application Δ A B f x))
          (Native.beta-trans (Algebra.beta-replace (SubSem.values σ)
            (Native.beta-sym (Confluence.steps-beta (Sem.Application.forward Δ A B f x))))
            (Native.beta-trans
              (Algebra.beta-app
                (Native.beta-trans (Native.beta-sym (SubSem.term-action σ f))
                  (Inversion.beta-path (sym (SubSem.conversion (Op.product Γ domain body)
                    (Inversion.beta-path (cong Read.read-type (product-sub σ A B))) (Action.reindex-term σ f)))))
                (Native.beta-sym (SubSem.term-action σ x)))
              (Confluence.steps-beta (Sem.Application.forward Γ domain body function argument))))))
