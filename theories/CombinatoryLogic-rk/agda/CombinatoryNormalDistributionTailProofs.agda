{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalDistributionTailProofs where
open import PTSPrelude
open import FiniteSyntax using (fzero)
import CombinatoryAnnotatedBracket as Context
import CombinatoryNormalAlgebra as N
import CombinatoryNormalDistributionTail as TailImpl
import CombinatoryNormalFamilyProductProofs as FamilyProof
import CombinatoryNormalDistributorProofs as DistributorProof
import CombinatoryNormalValues as V
import NativeTyping as Native
import BoundedReduction as Raw

module Tail {n a b : Nat} {Γ : Native.Context n} {Δ : Context.Context n}
  (wf₃ : Native.WellFormed Γ) (A₃ : N.Type Γ Δ a)
  (BxF : N.Type (N.native-extension A₃) (N.code-extension A₃) b) (c : Nat)
  (Cx′ : N.Term (N.product BxF (N.universe c))) where
  open TailImpl.Tail wf₃ A₃ BxF c Cx′ public
  abstract
    normal : (t : Native.Term (suc n)) → N.read-term Cx′ ≡ t
      → Raw.Normal (Raw.app (Raw.shift t) (Raw.var fzero))
      → N.read-type CxyType ≡ Raw.app (Raw.shift t) (Raw.var fzero)
    normal t eq nt = FamilyProof.normal wfFx BxF c Cx′ t eq nt
  private module Forward = DistributorProof.Forward wf₃ A₃ BxF CxyType
  source = Forward.source
  abstract
    forward : Raw.Steps source (N.read-term (V.Value.term value))
    forward = Forward.forward
