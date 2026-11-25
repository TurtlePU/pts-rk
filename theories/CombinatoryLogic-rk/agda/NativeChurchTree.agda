{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchTree where

-- A fixed-rank native Church code for arbitrary finite binary trees.
-- Numerals/atoms/programs are literal trees, not higher-rank universe values.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc; Fin)
open import CatalogueStages using ([]; _∷_; product-rank; fin-cases)
import CombinatoryDataTree as D
import NativeTyping as N
import NativeLeibniz as L
import NativeSubstitution as Sub
import NativeAlgebra as Algebra
import NativeCatalogueTelescope as T
import NativeTelescopeFold as Fold
import BoundedReduction as R
private variable n m a : Nat

branch : N.Term n → N.Term n
branch X = L.arrow X (L.arrow X X)
branch-rank : Nat → Nat
branch-rank r = max (suc r) (max (suc r) r)

methods : (r : Nat) → T.Telescope n (zero ∷ r ∷ branch-rank r ∷ []) r
methods r = T.bind (R.U r) (T.bind (R.var fzero)
  (T.bind (branch (R.var (fsuc fzero))) (T.end (R.var (fsuc (fsuc fzero))))))
code-type : Nat → N.Term n
code-type r = T.term (methods r)
code-rank : Nat → Nat
code-rank r = product-rank (zero ∷ r ∷ branch-rank r ∷ []) r

methods-typed : (Γ : N.Context n) (r : Nat) → T.Typed Γ (methods r)
methods-typed Γ r = N.universe r , N.lookup-var fzero ,
  L.arrow-sorted (N.lookup-var (fsuc fzero))
    (L.arrow-sorted (N.lookup-var (fsuc fzero)) (N.lookup-var (fsuc fzero))) ,
  N.lookup-var (fsuc (fsuc fzero))
code-sorted : (Γ : N.Context n) (r : Nat) → N.Typ Γ (code-type r) (R.U (code-rank r))
code-sorted Γ r = T.term-typed (methods r) (methods-typed Γ r)

body : D.Tree → N.Term n → N.Term n → N.Term n
body D.leaf z s = z
body (D.node l r) z s = R.app (R.app s (body l z s)) (body r z s)
body-typed : {Γ : N.Context n} {X z s : N.Term n}
  → N.Typ Γ z X → N.Typ Γ s (branch X) → (t : D.Tree) → N.Typ Γ (body t z s) X
body-typed hz hs D.leaf = hz
body-typed hz hs (D.node l r) = L.arrow-apply
  (L.arrow-apply hs (body-typed hz hs l)) (body-typed hz hs r)

branch-rename : (ρ : Fin m → Fin n) (X : N.Term m)
  → R.rename ρ (branch X) ≡ branch (R.rename ρ X)
branch-rename ρ X = L.arrow-rename ρ X (L.arrow X X)
  ∙ cong (L.arrow (R.rename ρ X)) (L.arrow-rename ρ X X)

encode : Nat → D.Tree → N.Term n
encode r t = Fold.close (methods r) (body t (R.var (fsuc fzero)) (R.var fzero))
encode-typed : (Γ : N.Context n) (r : Nat) (t : D.Tree) → N.Typ Γ (encode r t) (code-type r)
encode-typed Γ r t = Fold.close-typed (methods r) (methods-typed Γ r)
  (body-typed (N.lookup-var (fsuc fzero))
    (subst (N.Typ (Fold.last-context Γ (methods r)) (R.var fzero))
      (branch-rename fsuc (R.var (fsuc fzero))) (N.lookup-var fzero)) t)

arguments : (X z s : N.Term n) → Fin 3 → N.Term n
arguments X z s i = fin-cases (λ _ → N.Term _) i X
  (λ j → fin-cases (λ _ → N.Term _) j z (λ k → s))
fold : N.Term n → N.Term n → N.Term n → N.Term n → N.Term n
fold t X z s = R.app (R.app (R.app t X) z) s

body-replace : (σ : Fin m → N.Term n) (t : D.Tree) (z s : N.Term m)
  → R.replace σ (body t z s) ≡ body t (R.replace σ z) (R.replace σ s)
body-replace σ D.leaf z s = refl
body-replace σ (D.node l r) z s = cong₂ (λ u v → R.app (R.app (R.replace σ s) u) v)
  (body-replace σ l z s) (body-replace σ r z s)

fold-beta : (r : Nat) (t : D.Tree) (X z s : N.Term n)
  → R.Steps (fold (encode r t) X z s) (body t z s)
fold-beta r t X z s = subst (λ pair → R.Steps (fst pair) (snd pair))
  (λ i → fold (Algebra.replace-id (encode r t) i) X z s ,
    body-replace (Fold.filled (methods r) R.var (arguments X z s)) t
      (R.var (fsuc fzero)) (R.var fzero) i)
  (Fold.fold-beta (methods r) (body t (R.var (fsuc fzero)) (R.var fzero)) R.var (arguments X z s))

branch-replace : (σ : Fin m → N.Term n) (X : N.Term m)
  → R.replace σ (branch X) ≡ branch (R.replace σ X)
branch-replace σ X = L.arrow-replace σ X (L.arrow X X)
  ∙ cong (L.arrow (R.replace σ X)) (L.arrow-replace σ X X)

fold-typed : {Γ : N.Context n} {t X z s : N.Term n} (r : Nat)
  → N.Typ Γ t (code-type r) → N.Typ Γ X (R.U r)
  → N.Typ Γ z X → N.Typ Γ s (branch X) → N.Typ Γ (fold t X z s) X
fold-typed {Γ = Γ} {t} {X} {z} {s} r ht hX hz hs =
  Fold.run-typed (methods r) R.var (arguments X z s)
    (subst (N.Typ Γ t) (sym (Algebra.replace-id (code-type r))) ht)
    (hX , hz , subst (N.Typ Γ s)
      (sym (branch-replace (T.plug (T.plug R.var X) z) (R.var (fsuc fzero)))) hs , tt)
  where
  open import Cubical.Data.Unit using (tt)
