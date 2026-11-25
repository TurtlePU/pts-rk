{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryImageRules where

-- Seven finite first-order schemas encode the literal I/K/S image relation.
-- Weakening is certified by four structural rules over the same data carrier;
-- no recursive syntax operation is assumed as a native primitive.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import ChurchRuleSyntax as R
import CombinatoryDataTree as D
import CombinatoryLiteralPatterns as P

data Tuple (A : Set) : Nat → Set where
  [] : Tuple A zero
  _∷_ : ∀ {n} → A → Tuple A n → Tuple A (suc n)
infixr 20 _∷_
lookup : ∀ {A n} → Tuple A n → Fin n → A
lookup [] ()
lookup (x ∷ xs) i = St.fin-cases (λ _ → _) i x (lookup xs)

one : {P : Fin 1 → Set} → P fzero → (i : Fin 1) → P i
one {P} p i = St.fin-cases P i p (λ ())
two : {P : Fin 2 → Set} → P fzero → P (fsuc fzero) → (i : Fin 2) → P i
two {P} p q i = St.fin-cases P i p (one q)

private
  variable n : Nat
  v0 : R.Pattern (suc n)
  v0 = R.free fzero
  v1 : R.Pattern (suc (suc n))
  v1 = R.free (fsuc fzero)
  v2 : R.Pattern (suc (suc (suc n)))
  v2 = R.free (fsuc (fsuc fzero))
  v3 : R.Pattern (suc (suc (suc (suc n))))
  v3 = R.free (fsuc (fsuc (fsuc fzero)))
  v4 : R.Pattern (suc (suc (suc (suc (suc n)))))
  v4 = R.free (fsuc (fsuc (fsuc (fsuc fzero))))
  v5 : R.Pattern (suc (suc (suc (suc (suc (suc n))))))
  v5 = R.free (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
  v6 : R.Pattern (suc (suc (suc (suc (suc (suc (suc n)))))))
  v6 = R.free (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
  v7 : R.Pattern (suc (suc (suc (suc (suc (suc (suc (suc n))))))))
  v7 = R.free (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
  v8 : R.Pattern (suc (suc (suc (suc (suc (suc (suc (suc (suc n)))))))))
  v8 = R.free (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
  v9 : R.Pattern (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc n))))))))))
  v9 = R.free (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))

fields1 : R.Pattern n → R.Pattern n
fields1 x = R.node x R.leaf
fields2 : R.Pattern n → R.Pattern n → R.Pattern n
fields2 x y = R.node x (fields1 y)
fields3 : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
fields3 x y z = R.node x (fields2 y z)
tag : Nat → R.Pattern n → R.Pattern n
tag i x = R.node (R.literal (D.number i)) x
univ atom variable-code : R.Pattern n → R.Pattern n
univ x = tag 0 (fields1 x)
atom x = tag 1 (fields1 x)
variable-code x = tag 2 (fields1 x)
app : R.Pattern n → R.Pattern n → R.Pattern n
app f x = tag 3 (fields2 f x)
identity : R.Pattern n → R.Pattern n
identity a = atom (tag 3 (fields1 a))
constant : R.Pattern n → R.Pattern n → R.Pattern n
constant a b = atom (tag 0 (fields2 a b))
distributor : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
distributor a b c = atom (tag 2 (fields3 a b c))
shift : R.Pattern n → R.Pattern n → R.Pattern n
shift t u = tag 0 (fields2 t u)
image : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
image A f b = tag 1 (fields3 A f b)

shift-judgment : D.Tree → D.Tree → D.Tree
shift-judgment t u = D.tag 0 (D.field2 t u)
image-judgment : D.Tree → D.Tree → D.Tree → D.Tree
image-judgment A f b = D.tag 1 (D.field3 A f b)

schemas : Tuple R.Rule 7
schemas =
  R.rule 1 0 (λ ()) (shift (univ v0) (univ v0)) ∷
  R.rule 1 0 (λ ()) (shift (atom v0) (atom v0)) ∷
  R.rule 1 0 (λ ()) (shift (variable-code v0) (variable-code (R.node R.leaf v0))) ∷
  R.rule 4 2 (lookup (shift v0 v1 ∷ shift v2 v3 ∷ []))
    (shift (app v0 v2) (app v1 v3)) ∷
  R.rule 2 0 (λ ()) (image v1 (app (identity v0) v1) (variable-code R.leaf)) ∷
  R.rule 6 1 (lookup (shift v4 v5 ∷ []))
    (image v3 (app (app (app (constant v0 v1) v2) v3) v4) v5) ∷
  R.rule 10 2 (lookup (image v3 v6 v8 ∷ image v3 v7 v9 ∷ []))
    (image v3 (app (app (app (app (app (distributor v0 v1 v2) v3) v4) v5) v6) v7) (app v8 v9)) ∷ []

rules : Fin 7 → R.Rule
rules = lookup schemas

shifted : (t : P.Code n) → R.Derivation rules
  (shift-judgment (D.literal t) (D.literal (P.rename fsuc t)))
shifted (P.universe a) = R.apply fzero (lookup (D.number a ∷ [])) (λ ())
shifted (P.atom h) = R.apply (fsuc fzero) (lookup (D.atom h ∷ [])) (λ ())
shifted (P.var i) = R.apply (fsuc (fsuc fzero)) (lookup (D.number (St.index i) ∷ [])) (λ ())
shifted (f P.· x) = R.apply (fsuc (fsuc (fsuc fzero)))
  (lookup (D.literal f ∷ D.literal (P.rename fsuc f) ∷ D.literal x ∷ D.literal (P.rename fsuc x) ∷ []))
  (two (shifted f) (shifted x))

represented : {A f : P.Code n} {b : P.Code (suc n)} → P.Image A f b
  → R.Derivation rules (image-judgment (D.literal A) (D.literal f) (D.literal b))
represented {A = A} (P.identity a) = R.apply (fsuc (fsuc (fsuc (fsuc fzero))))
  (lookup (D.number a ∷ D.literal A ∷ [])) (λ ())
represented {A = A} (P.constant r a T t) = R.apply (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
  (lookup (D.number r ∷ D.number a ∷ D.literal T ∷ D.literal A ∷ D.literal t ∷ D.literal (P.rename fsuc t) ∷ []))
  (one (shifted t))
represented {A = A} (P.application a b c B C {f} {g} {u} {v} p q) =
  R.apply (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
    (lookup (D.number a ∷ D.number b ∷ D.number c ∷ D.literal A ∷ D.literal B ∷ D.literal C ∷
      D.literal f ∷ D.literal g ∷ D.literal u ∷ D.literal v ∷ []))
    (two (represented p) (represented q))
