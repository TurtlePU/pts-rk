{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchViewRuleLowering where

-- The same certificate-fusion proof at the head-view's larger data rank.
-- This gives the finite judgment dispatcher actual certificates at the rank
-- of the fields it reads, without another rule-table implementation.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero)
import NativeChurchRuleMapping as Mapping
import NativeChurchTreeView as View
import NativeChurchTree as Tree
import NativeTyping as N
import NativeAlgebra as Algebra
import NativeLeibniz as L
import BoundedReduction as R
private variable n m : Nat

replace : (σ : Fin m → N.Term n) (r : Nat) (t : N.Term m)
  → R.replace σ (View.lower r t) ≡ View.lower r (R.replace σ t)
replace σ r t = View.whole-replace σ r (View.view r t) ∙ cong (View.whole r) (View.replace σ r t)
rename : (ρ : Fin m → Fin n) (r : Nat) (t : N.Term m)
  → R.rename ρ (View.lower r t) ≡ View.lower r (R.rename ρ t)
rename ρ r t = sym (Algebra.replace-renaming ρ (View.lower r t))
  ∙ replace (λ i → R.var (ρ i)) r t ∙ cong (View.lower r) (Algebra.replace-renaming ρ t)
data-program : Nat → N.Term n
data-program r = R.lam (Tree.code-type (View.input-rank r)) (View.lower r (R.var fzero))
data-program-typed : (Γ : N.Context n) (r : Nat)
  → N.Typ Γ (data-program r) (L.arrow (Tree.code-type (View.input-rank r)) (Tree.code-type r))
data-program-typed Γ r = N.abstraction (Tree.code-sorted Γ (View.input-rank r))
  (View.lower-typed r (N.lookup-var fzero))
data-program-beta : (r : Nat) (t : N.Term n)
  → R.Steps (R.app (data-program r) t) (View.lower r t)
data-program-beta r t = subst (R.Steps _) (replace (R.single t) r (R.var fzero)) (R.next R.beta R.done)

mapping : Mapping.TreeMap
mapping = record
  { input-rank = View.input-rank
  ; lower = View.lower
  ; lower-typed = View.lower-typed
  ; replace = replace
  ; rename = rename
  ; congruence = View.lower-congruence
  ; leaf-beta = View.lower-leaf
  ; node-beta = View.lower-node
  ; program = data-program
  ; program-typed = data-program-typed
  ; program-beta = data-program-beta
  }
module Programs = Mapping.With mapping
-- Do not export the data helper's names in place of the original certificate
-- operations; the public program/apply below act on indexed certificates.
open Programs public
