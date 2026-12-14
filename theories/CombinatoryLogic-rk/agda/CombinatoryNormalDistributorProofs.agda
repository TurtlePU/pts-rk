{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalDistributorProofs where

open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import CombinatoryAnnotatedBracket as Context
import CombinatoryNormalAlgebra as N
import CombinatoryNormalRenaming as R
import CombinatoryPureRenaming as Pure
import CombinatoryNormalDistributor as Distributor
import CombinatoryNormalCompositionProofs as Composition
import CombinatoryNormalTemplates as TP
import NativeTyping as Native
import BoundedReduction as Raw

module Forward {n a b c : Nat} {Γ : Native.Context n} {Δ : Context.Context n}
  (wf : Native.WellFormed Γ) (A : N.Type Γ Δ a)
  (B : N.Type (N.native-extension A) (N.code-extension A) b)
  (C : N.Type (N.native-extension B) (N.code-extension B) c) where
  open Distributor.Distributor wf A B C
  private
    v0 : ∀ {m} → Native.Term (suc m)
    v0 = Raw.var fzero
    v1 : ∀ {m} → Native.Term (suc (suc m))
    v1 = Raw.var (fsuc fzero)
    v2 : ∀ {m} → Native.Term (suc (suc (suc m)))
    v2 = Raw.var (fsuc (fsuc fzero))
  body-source : Native.Term (suc (suc (suc n)))
  body-source = Raw.app (Raw.app v2 v0) (Raw.app v1 v0)
  source : Native.Term n
  source = Raw.lam (Raw.pi (N.read-type A) (Raw.pi (N.read-type B) (N.read-type C)))
    (Raw.lam (Raw.pi (Raw.shift (N.read-type A)) (Raw.rename (Pure.lift fsuc) (N.read-type B)))
      (Raw.lam (Raw.shift (Raw.shift (N.read-type A))) body-source))
  forward : Raw.Steps source (N.read-term term)
  forward = subst (λ t → Raw.Steps t (N.read-term term))
    (cong (Raw.lam (N.read-type Ftype))
      (cong₂ Raw.lam (cong₂ Raw.pi (R.Along.read-type ρf A) (R.Along.read-type ρfx B))
        (cong (λ D → Raw.lam D body-source) (cong Raw.shift (R.Along.read-type ρf A)))))
    (TP.forward-bind Ftype Composed.template (Composition.Forward.source wf₄ A₄ BxG CxyF f₄)
      (Composition.Forward.forward wf₄ A₄ BxG CxyF f₄))
