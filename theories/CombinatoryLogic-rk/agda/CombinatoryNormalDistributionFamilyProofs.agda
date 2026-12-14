{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalDistributionFamilyProofs where

open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
open import Cubical.Data.Unit using (tt)
import CombinatoryAnnotatedBracket as Context
import CombinatoryNormalAlgebra as N
import CombinatoryNormalRenaming as R
import CombinatoryNormalWeakening as W
import CombinatoryNormalOpeningProofs as Open
import CombinatoryNormalFamilyProductProofs as FamilyProof
import CombinatoryNormalDistributionFamily as FamilyImpl
import CombinatoryNormalDistributionTailProofs as TailProof
import CombinatoryNormalDistributorProofs as Distributor
import CombinatoryNormalValues as V
import CombinatoryNormalTemplates as Template
import NativeTyping as Native
import NativeConfluence as Confluence
import BoundedReduction as Raw

module Forward {n a b : Nat} {Γ : Native.Context n} {Δ : Context.Context n}
  (wf₂ : Native.WellFormed Γ) (A₂ : N.Type Γ Δ a)
  (Bx : N.Type (N.native-extension A₂) (N.code-extension A₂) b) (c : Nat) where
  open FamilyImpl.Family wf₂ A₂ Bx c
  private module Fresh = W.Fresh A₂ Cbody
  private module TP = TailProof.Tail wf₃ A₃ BxF c Cx′
  private
    v0 : ∀ {m} → Native.Term (suc m)
    v0 = Raw.var fzero
    v1 : ∀ {m} → Native.Term (suc (suc m))
    v1 = Raw.var (fsuc fzero)
    v2 : ∀ {m} → Native.Term (suc (suc (suc m)))
    v2 = Raw.var (fsuc (fsuc fzero))
  abstract
    Cx-exact : N.read-term Cx ≡ Raw.app v1 v0
    Cx-exact = Open.normal wf₃ Fresh.domain Fresh.family Fresh.term v0 refl (tt , tt , tt)
    converted-read : N.read-term Cx′ ≡ N.read-term Cx
    converted-read = refl
    Cxy-exact : N.read-type Tail.CxyType ≡ Raw.app (Raw.app v2 v1) v0
    Cxy-exact = TP.normal (Raw.app v1 v0) (converted-read ∙ Cx-exact)
      ((tt , tt , tt) , tt , tt)
  source : Native.Term n
  source = Raw.lam (N.read-type Ctype) TP.source
  forward : Raw.Steps source (N.read-term (V.Value.term value))
  forward = Template.forward-bind Ctype Tail.template TP.source TP.forward
