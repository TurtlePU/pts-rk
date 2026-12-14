{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalFamilyProductProofs where

open import PTSPrelude
open import FiniteSyntax using (fzero)
import CombinatoryAnnotatedBracket as Context
import CombinatoryNormalAlgebra as N
import CombinatoryNormalFunctionOperations as F
import CombinatoryNormalOpeningProofs as Open
import NativeTyping as Native
import BoundedReduction as Raw

normal : {n a : Nat} {Γ : Native.Context n} {Δ : Context.Context n}
  (wf : Native.WellFormed Γ) (A : N.Type Γ Δ a) (b : Nat)
  (f : N.Term (N.product A (N.universe b))) (t : Native.Term n)
  → N.read-term f ≡ t → Raw.Normal (Raw.app (Raw.shift t) (Raw.var fzero))
  → N.read-type (F.FamilyProduct.body wf A b f) ≡ Raw.app (Raw.shift t) (Raw.var fzero)
normal wf A b f t eq nt = Open.normal wf A (N.universe b) f t eq nt
