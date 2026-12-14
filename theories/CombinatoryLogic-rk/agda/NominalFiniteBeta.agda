{-# OPTIONS --cubical --safe --guardedness #-}
module NominalFiniteBeta where
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import NominalStructure using (body)
open import NativeTyping using (Beta; beta-trans; beta-sym)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT
import NativeConfluence as Confluence
import NativeInversion as Inversion
import NativeCatalogueAtoms as Atoms
import NativeCombinators as SK
import BoundedReduction as R
import NominalModel as Interface
import NominalModelApplication as Application
import NominalTupleApplication as Tuples
import NominalContextEquality as Equality

module Laws (model : Interface.Model) (operation : Application.Application model) where
  module M = Interface.Model model
  module C = Tuples.Chains model operation

  args2 : {Γ : M.Con} → M.Tm Γ → M.Tm Γ → Fin 2 → M.Tm Γ
  args2 A x i = R.caseFin i A (λ j → R.caseFin j x (λ ()))
  args4 : {Γ : M.Con} → M.Tm Γ → M.Tm Γ → M.Tm Γ → M.Tm Γ → Fin 4 → M.Tm Γ
  args4 A B x y i = R.caseFin i A (λ j → R.caseFin j B (args2 x y))

  abstract
    I1 : {Γ : M.Con} (a : Nat) (head A x out : M.Tm Γ)
      → ∥ Beta (Atoms.I1 a) (body head) ∥₁
      → C.Chain 2 head (args2 A x) out → out ≡ x
    I1 a head A x out start chain = Equality.term-beta out x
      (PT.rec2 squash₁ (λ initial applied → ∣ beta-trans (beta-sym applied)
        (beta-trans (C.run-beta 2 (λ i → body (args2 A x i)) (beta-sym initial))
          (Confluence.steps-beta (Atoms.I1-beta a (body A) (body x)))) ∣₁)
        start (C.chain-sound 2 head (args2 A x) out chain))

    I7 : {Γ : M.Con} (a b : Nat) (head A x out u : M.Tm Γ)
      → ∥ Beta (Atoms.I7 a b) (body head) ∥₁ → body u ≡ R.U b
      → C.Chain 2 head (args2 A x) out → out ≡ u
    I7 a b head A x out u start cu chain = Equality.term-beta out u
      (PT.rec2 squash₁ (λ initial applied → ∣ beta-trans (beta-sym applied)
        (beta-trans (C.run-beta 2 (λ i → body (args2 A x i)) (beta-sym initial))
          (beta-trans (Confluence.steps-beta (Atoms.I7-beta a b (body A) (body x)))
            (Inversion.beta-path (sym cu)))) ∣₁)
        start (C.chain-sound 2 head (args2 A x) out chain))

    K : {Γ : M.Con} (a b : Nat) (head A B x y out : M.Tm Γ)
      → ∥ Beta (SK.K a b) (body head) ∥₁
      → C.Chain 4 head (args4 A B x y) out → out ≡ x
    K a b head A B x y out start chain = Equality.term-beta out x
      (PT.rec2 squash₁ (λ initial applied → ∣ beta-trans (beta-sym applied)
        (beta-trans (C.run-beta 4 (λ i → body (args4 A B x y i)) (beta-sym initial))
          (Confluence.steps-beta (SK.K-beta a b (body A) (body B) (body x) (body y)))) ∣₁)
        start (C.chain-sound 4 head (args4 A B x y) out chain))
