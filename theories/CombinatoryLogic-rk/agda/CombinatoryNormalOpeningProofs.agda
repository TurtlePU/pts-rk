{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalOpeningProofs where

open import PTSPrelude
open import FiniteSyntax using (fzero)
import CombinatoryAnnotatedBracket as Context
import CombinatoryNormalAlgebra as N
import CombinatoryNormalRenaming as R
import NativeTyping as Native
import NativeConfluence as Confluence
import BoundedReduction as Raw

normal : {n a b : Nat} {Γ : Native.Context n} {Δ : Context.Context n}
  (wf : Native.WellFormed Γ) (A : N.Type Γ Δ a)
  (B : N.Type (N.native-extension A) (N.code-extension A) b)
  (f : N.Term (N.product A B)) (t : Native.Term n)
  → N.read-term f ≡ t → Raw.Normal (Raw.app (Raw.shift t) (Raw.var fzero))
  → N.read-term (R.OpenFunction.term wf A B f) ≡ Raw.app (Raw.shift t) (Raw.var fzero)
normal wf A B f t eq nt = sym (Confluence.normal-steps-identity nt
  (subst (λ u → Raw.Steps u (N.read-term (R.OpenFunction.term wf A B f)))
    (cong (λ g → Raw.app (Raw.shift g) (Raw.var fzero)) eq)
    (R.OpenFunction.forwards wf A B f)))
