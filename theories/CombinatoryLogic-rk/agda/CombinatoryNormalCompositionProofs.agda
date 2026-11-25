{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalCompositionProofs where

open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import CombinatoryAnnotatedBracket as Context
import CombinatoryNormalAlgebra as N
import CombinatoryNormalRenaming as R
import CombinatoryNormalComposition as Composition
import CombinatoryNormalTemplates as TP
import NativeTyping as Native
import BoundedReduction as Raw

module Forward {n a b c : Nat} {Γ : Native.Context n} {Δ : Context.Context n}
  (wf : Native.WellFormed Γ) (A : N.Type Γ Δ a)
  (B : N.Type (N.native-extension A) (N.code-extension A) b)
  (C : N.Type (N.native-extension B) (N.code-extension B) c)
  (f : N.Term (N.product A (N.product B C))) where
  open Composition.Compose wf A B C f
  private
    v0 : ∀ {m} → Native.Term (suc m)
    v0 = Raw.var fzero
    v1 : ∀ {m} → Native.Term (suc (suc m))
    v1 = Raw.var (fsuc fzero)

  body-source : Native.Term (suc (suc n))
  body-source = Raw.app (Raw.app (Raw.shift (Raw.shift (N.read-term f))) v0) (Raw.app v1 v0)
  source : Native.Term n
  source = Raw.lam (Raw.pi (N.read-type A) (N.read-type B)) (Raw.lam (Raw.shift (N.read-type A)) body-source)

  fx-forward : Raw.Steps (Raw.app (Raw.shift (Raw.shift (N.read-term f))) v0) (N.read-term fx)
  fx-forward = subst (λ t → Raw.Steps t (N.read-term fx))
    (cong (λ f → Raw.app (Raw.shift f) v0) (R.Along.read-term ρ f))
    (R.OpenFunction.forwards wfG A′ F′ f′)
  gx-forward : Raw.Steps (Raw.app v1 v0) (N.read-term gx)
  gx-forward = R.OpenFunction.forwards wfG A′ B′ g′
  body-forward : Raw.Steps body-source (N.read-term body)
  body-forward = Raw.steps-trans (Raw.steps-app fx-forward gx-forward) (N.Application.forwards wfGx B′ C′ fx′ gx)
  forward : Raw.Steps source (N.read-term term)
  forward = subst (λ t → Raw.Steps t (N.read-term term))
    (cong (λ D → Raw.lam (Raw.pi (N.read-type A) (N.read-type B)) (Raw.lam D body-source)) (R.Along.read-type ρ A))
    (TP.forward-bind G (TP.bind A′ (TP.end body)) (Raw.lam (N.read-type A′) body-source)
      (TP.forward-bind A′ (TP.end body) body-source body-forward))
