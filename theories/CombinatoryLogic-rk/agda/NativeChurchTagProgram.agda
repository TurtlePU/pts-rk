{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchTagProgram where

-- The dispatcher is a single closed original PTS program. Fixed choice
-- states have explicit ranks; the arbitrary input/branches are never quoted.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import CombinatoryDataTree as D
import NativeTyping as N
import NativeChurchChoice as C
import NativeChurchTagDispatch as Tag
import NativeChurchTree as Tree
import NativeAlgebra as Algebra
import NativeSubstitution as Sub
import NativeLeibniz as L
import BoundedReduction as R
private variable n m : Nat

empty : Fin zero → Fin n
empty ()
closed : N.Term zero → N.Term n
closed = R.rename empty
closed-typed : {t T : N.Term zero} (Γ : N.Context n)
  → N.Typ N.empty t T → N.Typ Γ (closed t) (closed T)
closed-typed Γ h = Sub.strict-renaming (λ ()) h
closed-replace : (σ : Fin m → N.Term n) (t : N.Term zero)
  → R.replace σ (closed t) ≡ closed t
closed-replace σ t = Algebra.replace-rename empty σ t
  ∙ Algebra.replace-cong _ (λ i → R.var (empty i)) (λ ()) t
  ∙ Algebra.replace-renaming empty t
zero-state step-state : (r k : Nat) → N.Term n
zero-state r k = closed (C.selector r (suc k) fzero)
step-state r k = closed (Tag.step r k)
zero-typed : (Γ : N.Context n) (r k : Nat) → N.Typ Γ (zero-state r k) (Tag.state r k)
zero-typed Γ r k = subst (N.Typ Γ (zero-state r k)) (C.choice-rename empty r (suc k))
  (closed-typed Γ (C.selector-typed N.empty r (suc k) fzero))
step-typed : (Γ : N.Context n) (r k : Nat) → N.Typ Γ (step-state r k) (Tree.branch (Tag.state r k))
step-typed Γ r k = subst (N.Typ Γ (step-state r k))
  (Tree.branch-rename empty (Tag.state r k) ∙ cong Tree.branch (C.choice-rename empty r (suc k)))
  (closed-typed Γ (Tag.step-typed N.empty r k))
classify : (r k : Nat) → N.Term n → N.Term n
classify r k t = Tree.fold t (Tag.state r k) (zero-state r k) (step-state r k)
classify-typed : {Γ : N.Context n} {t : N.Term n} (r k : Nat)
  → N.Typ Γ t (Tree.code-type (Tag.input-rank r k)) → N.Typ Γ (classify r k t) (Tag.state r k)
classify-typed {Γ = Γ} r k ht = Tree.fold-typed (Tag.input-rank r k) ht
  (C.choice-sorted Γ r (suc k)) (zero-typed Γ r k) (step-typed Γ r k)
classify-replace : (σ : Fin m → N.Term n) (r k : Nat) (t : N.Term m)
  → R.replace σ (classify r k t) ≡ classify r k (R.replace σ t)
classify-replace σ r k t i = Tree.fold (R.replace σ t)
  (C.choice-replace σ r (suc k) i) (closed-replace σ (C.selector r (suc k) fzero) i)
  (closed-replace σ (Tag.step r k) i)
program : (r k : Nat) → N.Term n
program r k = R.lam (Tree.code-type (Tag.input-rank r k)) (classify r k (R.var fzero))
program-typed : (Γ : N.Context n) (r k : Nat)
  → N.Typ Γ (program r k) (L.arrow (Tree.code-type (Tag.input-rank r k)) (Tag.state r k))
program-typed Γ r k = N.abstraction (Tree.code-sorted Γ (Tag.input-rank r k))
  (subst (N.Typ (N.extend Γ (Tree.code-type (Tag.input-rank r k))) (classify r k (R.var fzero)))
    (sym (C.choice-rename fsuc r (suc k))) (classify-typed r k (N.lookup-var fzero)))
program-beta : (r k : Nat) (t : N.Term n)
  → R.Steps (R.app (program r k) t) (classify r k t)
program-beta r k t = subst (R.Steps _) (classify-replace (R.single t) r k (R.var fzero)) (R.next R.beta R.done)

zero-beta : (r k : Nat) (X : N.Term n) (xs : Fin (suc k) → N.Term n)
  → R.Steps (C.eliminate (suc k) (zero-state r k) X xs) (xs fzero)
zero-beta r k X xs = subst (λ t → R.Steps (C.eliminate (suc k) t X xs) (xs fzero))
  (Algebra.replace-renaming empty (C.selector r (suc k) fzero))
  (C.selector-beta-sub r (suc k) fzero (λ i → R.var (empty i)) X xs)
step-beta : (r k : Nat) (l t X : N.Term n) (xs : Fin (suc k) → N.Term n)
  → R.Steps (C.eliminate (suc k) (R.app (R.app (step-state r k) l) t) X xs)
      (C.eliminate (suc k) t X (λ i → xs (Tag.advance k i)))
step-beta r k l t X xs = subst
  (λ s → R.Steps (C.eliminate (suc k) (R.app (R.app s l) t) X xs)
    (C.eliminate (suc k) t X (λ i → xs (Tag.advance k i))))
  (Algebra.replace-renaming empty (Tag.step r k))
  (Tag.step-eliminate-beta-sub r k (λ i → R.var (empty i)) l t X xs)
body-beta : (r k number : Nat) (X : N.Term n) (xs : Fin (suc k) → N.Term n)
  → R.Steps (C.eliminate (suc k) (Tree.body (D.number number) (zero-state r k) (step-state r k)) X xs)
      (xs (Tag.index k number))
body-beta r k zero X xs = zero-beta r k X xs
body-beta r k (suc j) X xs = R.steps-trans
  (step-beta r k (zero-state r k) (Tree.body (D.number j) (zero-state r k) (step-state r k)) X xs)
  (body-beta r k j X (λ i → xs (Tag.advance k i)))
apply : (r k : Nat) → N.Term n → N.Term n → (Fin (suc k) → N.Term n) → N.Term n
apply r k t X xs = C.eliminate (suc k) (R.app (program r k) t) X xs
apply-typed : {Γ : N.Context n} {t X : N.Term n} (r k : Nat) (xs : Fin (suc k) → N.Term n)
  → N.Typ Γ t (Tree.code-type (Tag.input-rank r k)) → N.Typ Γ X (R.U r)
  → ((i : Fin (suc k)) → N.Typ Γ (xs i) X) → N.Typ Γ (apply r k t X xs) X
apply-typed {Γ = Γ} r k xs ht hX hxs = C.eliminate-typed r (suc k) xs
  (L.arrow-apply (program-typed Γ r k) ht) hX hxs
number-beta : (r k j : Nat) (X : N.Term n) (xs : Fin (suc k) → N.Term n)
  → R.Steps (apply r k (Tree.encode (Tag.input-rank r k) (D.number j)) X xs) (xs (Tag.index k j))
number-beta r k j X xs = R.steps-trans
  (C.apply-steps (suc k) xs (R.steps-app (program-beta r k (Tree.encode (Tag.input-rank r k) (D.number j))) R.done))
  (R.steps-trans (C.apply-steps (suc k) xs (R.steps-app
    (Tree.fold-beta (Tag.input-rank r k) (D.number j) (Tag.state r k) (zero-state r k) (step-state r k)) R.done))
    (body-beta r k j X xs))
tag-beta : (r k : Nat) (i : Fin (suc k)) (X : N.Term n) (xs : Fin (suc k) → N.Term n)
  → R.Steps (apply r k (Tree.encode (Tag.input-rank r k) (D.number (St.index i))) X xs) (xs i)
tag-beta r k i X xs = subst (R.Steps _) (cong xs (Tag.index-bounded k i))
  (number-beta r k (St.index i) X xs)

program-sorted : (Γ : N.Context n) (r k : Nat)
  → N.Typ Γ (L.arrow (Tree.code-type (Tag.input-rank r k)) (Tag.state r k))
      (R.U (max (suc (Tree.code-rank (Tag.input-rank r k))) (Tag.input-rank r k)))
program-sorted Γ r k = L.arrow-sorted (Tree.code-sorted Γ (Tag.input-rank r k))
  (C.choice-sorted Γ r (suc k))
congruence : (r k : Nat) {t u : N.Term n} (X : N.Term n) (xs : Fin (suc k) → N.Term n)
  → N.Beta t u → N.Beta (apply r k t X xs) (apply r k u X xs)
congruence r k X xs p = C.apply-beta (suc k) xs
  (Algebra.beta-app (Algebra.beta-app N.beta-refl p) N.beta-refl)
