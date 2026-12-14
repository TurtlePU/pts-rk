{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchTreeConstructors where

-- Actual native tree constructor code, valid for arbitrary typed Church
-- children. Its fold computes without inspecting or normalizing those inputs.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import NativeChurchTree
import NativeTyping as N
import NativeSubstitution as Sub
import NativeAlgebra as Algebra
import NativeTelescopeFold as Fold
import NativeLeibniz as L
import BoundedReduction as R
private variable n m : Nat

shift3 : N.Term n → N.Term (suc (suc (suc n)))
shift3 t = R.shift (R.shift (R.shift t))
use-node : N.Term n → N.Term n → N.Term n → N.Term n → N.Term n → N.Term n
use-node l t X z s = R.app (R.app s (fold l X z s)) (fold t X z s)
node : Nat → N.Term n → N.Term n → N.Term n
node r l t = Fold.close (methods r)
  (use-node (shift3 l) (shift3 t) (R.var (fsuc (fsuc fzero))) (R.var (fsuc fzero)) (R.var fzero))

node-typed : {Γ : N.Context n} {l t : N.Term n} (r : Nat)
  → N.Typ Γ l (code-type r) → N.Typ Γ t (code-type r)
  → N.Typ Γ (node r l t) (code-type r)
node-typed {Γ = Γ} r hl ht = Fold.close-typed (methods r) (methods-typed Γ r)
  (L.arrow-apply (L.arrow-apply hs
    (fold-typed r (Sub.weakening (Sub.weakening (Sub.weakening hl))) hX hz hs))
    (fold-typed r (Sub.weakening (Sub.weakening (Sub.weakening ht))) hX hz hs))
  where
  Ξ = Fold.last-context Γ (methods r)
  hX : N.Typ Ξ (R.var (fsuc (fsuc fzero))) (R.U r)
  hX = N.lookup-var (fsuc (fsuc fzero))
  hz : N.Typ Ξ (R.var (fsuc fzero)) (R.var (fsuc (fsuc fzero)))
  hz = N.lookup-var (fsuc fzero)
  hs : N.Typ Ξ (R.var fzero) (branch (R.var (fsuc (fsuc fzero))))
  hs = subst (N.Typ Ξ (R.var fzero))
    (branch-rename fsuc (R.var (fsuc fzero))) (N.lookup-var fzero)

filled-shift3 : (r : Nat) (X z s t : N.Term n)
  → R.replace (Fold.filled (methods r) R.var (arguments X z s)) (shift3 t) ≡ t
filled-shift3 r X z s t =
  Algebra.replace-rename fsuc (Fold.filled (methods r) R.var (arguments X z s)) (R.shift (R.shift t))
  ∙ Algebra.replace-rename fsuc (λ i → Fold.filled (methods r) R.var (arguments X z s) (fsuc i)) (R.shift t)
  ∙ Algebra.replace-rename fsuc (λ i → Fold.filled (methods r) R.var (arguments X z s) (fsuc (fsuc i))) t
  ∙ Algebra.replace-id t

fold-node-beta : (r : Nat) (l t X z s : N.Term n)
  → R.Steps (fold (node r l t) X z s) (use-node l t X z s)
fold-node-beta r l t X z s = subst (λ endpoints → R.Steps (fst endpoints) (snd endpoints))
  (λ i → fold (Algebra.replace-id (node r l t) i) X z s ,
    use-node (filled-shift3 r X z s l i) (filled-shift3 r X z s t i) X z s)
  (Fold.fold-beta (methods r)
    (use-node (shift3 l) (shift3 t) (R.var (fsuc (fsuc fzero))) (R.var (fsuc fzero)) (R.var fzero))
    R.var (arguments X z s))

node-program : Nat → N.Term n
node-program r = R.lam (code-type r) (R.lam (code-type r)
  (node r (R.var (fsuc fzero)) (R.var fzero)))
node-program-typed : (Γ : N.Context n) (r : Nat)
  → N.Typ Γ (node-program r) (L.arrow (code-type r) (L.arrow (code-type r) (code-type r)))
node-program-typed Γ r = N.abstraction (code-sorted Γ r)
  (N.abstraction (code-sorted (N.extend Γ (code-type r)) r)
    (node-typed r (N.lookup-var (fsuc fzero)) (N.lookup-var fzero)))
