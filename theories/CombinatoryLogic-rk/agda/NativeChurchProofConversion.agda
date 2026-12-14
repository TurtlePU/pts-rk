{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchProofConversion where
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import ChurchRuleSyntax as Rule
import NativeChurchRuleMethods as M
import NativeChurchProofFamily as Family
import NativeTyping as N
import NativeAlgebra as A
import BoundedReduction as R
private variable n k : Nat

index-beta : (r q : Nat) (rules : Fin k → Rule.Rule) {J K : N.Term n}
  → N.Beta J K → N.Beta (M.proof-type r q rules J) (M.proof-type r q rules K)
index-beta {k = k} r q rules {J} {K} p = A.beta-pi N.beta-refl
  (Family.arrows-beta k (λ i → M.method r (rules i) (R.var fzero)) (λ i → M.method r (rules i) (R.var fzero))
    (R.app (R.var fzero) (R.shift J)) (R.app (R.var fzero) (R.shift K))
    (λ _ → N.beta-refl) (A.beta-app N.beta-refl (A.beta-rename fsuc p)))
