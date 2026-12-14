{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchTreeNaturality where

-- Literal quotation is closed and constructors compute on quoted children.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CombinatoryDataTree as D
import NativeTyping as N
import NativeChurchTree as T
import NativeChurchTreeConstructors as C
import NativeAlgebra as Algebra
import BoundedReduction as R
private variable m n : Nat

body-rename : (ρ : Fin m → Fin n) (t : D.Tree) (z s : N.Term m)
  → R.rename ρ (T.body t z s) ≡ T.body t (R.rename ρ z) (R.rename ρ s)
body-rename ρ D.leaf z s = refl
body-rename ρ (D.node l r) z s = cong₂ (λ u v → R.app (R.app (R.rename ρ s) u) v)
  (body-rename ρ l z s) (body-rename ρ r z s)

encode-rename : (ρ : Fin m → Fin n) (r : Nat) (t : D.Tree)
  → R.rename ρ (T.encode r t) ≡ T.encode r t
encode-rename ρ r t = cong (R.lam (R.U r))
  (cong (R.lam (R.var fzero))
    (cong (R.lam (T.branch (R.var (fsuc fzero))))
      (body-rename (R.liftRenaming (R.liftRenaming (R.liftRenaming ρ))) t
        (R.var (fsuc fzero)) (R.var fzero))))

encode-shift3 : (r : Nat) (t : D.Tree) → C.shift3 (T.encode {n = n} r t) ≡ T.encode r t
encode-shift3 r t = cong (λ x → R.shift (R.shift x)) (encode-rename fsuc r t)
  ∙ cong R.shift (encode-rename fsuc r t) ∙ encode-rename fsuc r t

encode-replace : (σ : Fin m → N.Term n) (r : Nat) (t : D.Tree)
  → R.replace σ (T.encode r t) ≡ T.encode r t
encode-replace σ r t = cong (R.lam (R.U r))
  (cong (R.lam (R.var fzero))
    (cong (R.lam (T.branch (R.var (fsuc fzero))))
      (T.body-replace (R.liftSubstitution (R.liftSubstitution (R.liftSubstitution σ))) t
        (R.var (fsuc fzero)) (R.var fzero))))

node-encoded-beta : (r : Nat) (l t : D.Tree)
  → R.Steps (C.node r (T.encode {n = n} r l) (T.encode r t)) (T.encode r (D.node l t))
node-encoded-beta r l t = subst (λ terms → R.Steps
    (R.lam (R.U r) (R.lam (R.var fzero) (R.lam (T.branch (R.var (fsuc fzero)))
      (C.use-node (fst terms) (snd terms) (R.var (fsuc (fsuc fzero))) (R.var (fsuc fzero)) (R.var fzero)))))
    (T.encode r (D.node l t)))
  (λ i → sym (encode-shift3 r l) i , sym (encode-shift3 r t) i)
  (R.steps-lam R.done (R.steps-lam R.done (R.steps-lam R.done
    (R.steps-app (R.steps-app R.done
      (T.fold-beta r l (R.var (fsuc (fsuc fzero))) (R.var (fsuc fzero)) (R.var fzero)))
      (T.fold-beta r t (R.var (fsuc (fsuc fzero))) (R.var (fsuc fzero)) (R.var fzero))))))

shift3-replace : (σ : Fin m → N.Term n) (t : N.Term m)
  → R.replace (R.liftSubstitution (R.liftSubstitution (R.liftSubstitution σ))) (C.shift3 t)
    ≡ C.shift3 (R.replace σ t)
shift3-replace σ t = Algebra.replace-shift (R.liftSubstitution (R.liftSubstitution σ)) (R.shift (R.shift t))
  ∙ cong R.shift (Algebra.replace-shift (R.liftSubstitution σ) (R.shift t))
  ∙ cong (λ x → R.shift (R.shift x)) (Algebra.replace-shift σ t)

node-replace : (σ : Fin m → N.Term n) (r : Nat) (l t : N.Term m)
  → R.replace σ (C.node r l t) ≡ C.node r (R.replace σ l) (R.replace σ t)
node-replace σ r l t = cong (R.lam (R.U r))
  (cong (R.lam (R.var fzero)) (cong (R.lam (T.branch (R.var (fsuc fzero))))
    (cong₂ (λ u v → C.use-node u v (R.var (fsuc (fsuc fzero))) (R.var (fsuc fzero)) (R.var fzero))
      (shift3-replace σ l) (shift3-replace σ t))))

node-beta : {l l′ t t′ : N.Term n} (r : Nat) → N.Beta l l′ → N.Beta t t′
  → N.Beta (C.node r l t) (C.node r l′ t′)
node-beta r pl pt = Algebra.beta-lam N.beta-refl (Algebra.beta-lam N.beta-refl
  (Algebra.beta-lam N.beta-refl (Algebra.beta-app (Algebra.beta-app N.beta-refl
    (Algebra.beta-app (Algebra.beta-app (Algebra.beta-app
      (Algebra.beta-rename fsuc (Algebra.beta-rename fsuc (Algebra.beta-rename fsuc pl))) N.beta-refl) N.beta-refl) N.beta-refl))
    (Algebra.beta-app (Algebra.beta-app (Algebra.beta-app
      (Algebra.beta-rename fsuc (Algebra.beta-rename fsuc (Algebra.beta-rename fsuc pt))) N.beta-refl) N.beta-refl) N.beta-refl))))
