{-# OPTIONS --cubical --safe --guardedness #-}
module NominalFiniteSubstitution where

-- Saturated dependent S in an ordinary native target. Every application
-- is an actual typed edge; no source interpreter or desired law is assumed.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import NominalStructure using (body)
open import NativeTyping using (Beta; beta-trans; beta-sym)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT
import NativeAlgebra as Algebra
import NativeConfluence as Confluence
import NativeCombinators as SK
import BoundedReduction as R
import NominalModel as Interface
import NominalModelApplication as Application
import NominalTupleApplication as Tuples
import NominalContextEquality as Equality

module Laws (model : Interface.Model) (operation : Application.Application model) where
  module M = Interface.Model model
  module C = Tuples.Chains model operation

  args1 : {Γ : M.Con} → M.Tm Γ → Fin 1 → M.Tm Γ
  args1 x i = R.caseFin i x (λ ())
  args2 : {Γ : M.Con} → M.Tm Γ → M.Tm Γ → Fin 2 → M.Tm Γ
  args2 g x i = R.caseFin i g (args1 x)
  args6 : {Γ : M.Con} → M.Tm Γ → M.Tm Γ → M.Tm Γ → M.Tm Γ → M.Tm Γ → M.Tm Γ → Fin 6 → M.Tm Γ
  args6 A B C f g x i = R.caseFin i A (λ j → R.caseFin j B
    (λ k → R.caseFin k C (λ l → R.caseFin l f (args2 g x))))

  abstract
    S : {Γ : M.Con} (a b c : Nat) (head A B C f g x out fx gx right : M.Tm Γ)
      → ∥ Beta (SK.S a b c) (body head) ∥₁
      → C.Chain 6 head (args6 A B C f g x) out
      → C.Chain 1 f (args1 x) fx → C.Chain 1 g (args1 x) gx
      → C.Chain 1 fx (args1 gx) right → out ≡ right
    S {Γ} a b c head A B C f g x out fx gx right start chain f-edge g-edge last-edge =
      Equality.term-beta out right (PT.rec2 squash₁ (λ left rhs → ∣ beta-trans left rhs ∣₁)
        saturated (PT.rec2 squash₁ (λ pair last → ∣ beta-trans pair last ∣₁)
          (PT.rec2 squash₁ (λ p q → ∣ Algebra.beta-app p q ∣₁)
            (C.chain-sound 1 f (args1 x) fx f-edge) (C.chain-sound 1 g (args1 x) gx g-edge))
          (C.chain-sound 1 fx (args1 gx) right last-edge)))
      where
      saturated : ∥ Beta (body out) (R.app (R.app (body f) (body x)) (R.app (body g) (body x))) ∥₁
      saturated = PT.rec2 squash₁ (λ initial applied → ∣ beta-trans (beta-sym applied)
        (beta-trans (C.run-beta 6 (λ i → body (args6 A B C f g x i)) (beta-sym initial))
          (Confluence.steps-beta (SK.S-beta a b c (body A) (body B) (body C) (body f) (body g) (body x)))) ∣₁)
        start (C.chain-sound 6 head (args6 A B C f g x) out chain)
