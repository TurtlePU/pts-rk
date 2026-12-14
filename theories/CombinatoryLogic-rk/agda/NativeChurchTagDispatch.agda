{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchTagDispatch where

-- A bounded numeral dispatcher.  The fixed bound belongs to the method
-- table, not to the input tree or certificate depth. Every branch is an
-- arbitrary native inhabitant; no quotation/no-junk premise is used.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import CombinatoryDataTree as D
import NativeChurchChoice as C
import NativeChurchTree as Tree
import NativeTyping as N
import NativeLeibniz as L
import NativeAlgebra as Algebra
import NativeSubstitution as Sub
import NativeCatalogueTelescope as T
import NativeTelescopeFold as F
import BoundedReduction as R
private variable n m : Nat

advance : (bound : Nat) → Fin (suc bound) → Fin (suc bound)
advance zero i = fzero
advance (suc k) i = R.caseFin i (fsuc fzero) (λ j → fsuc (advance k j))
index : (bound number : Nat) → Fin (suc bound)
index k zero = fzero
index k (suc j) = advance k (index k j)
state : (r bound : Nat) → N.Term n
state r bound = C.choice r (suc bound)
input-rank : (r bound : Nat) → Nat
input-rank r bound = C.rank r (suc bound)

step : (r bound : Nat) → N.Term n
step r k = R.lam (state r k) (R.lam (state r k)
  (C.map r (suc k) (suc k) (advance k) (R.var fzero)))
branch-exact : (r k : Nat) → Tree.branch (state {n = n} r k)
  ≡ R.pi (state r k) (R.pi (state r k) (state r k))
branch-exact r k = cong (R.pi (state r k))
  (L.arrow-rename fsuc (state r k) (state r k)
    ∙ cong₂ L.arrow (C.choice-rename fsuc r (suc k)) (C.choice-rename fsuc r (suc k))
    ∙ cong (R.pi (state r k)) (C.choice-rename fsuc r (suc k)))
step-typed : (Γ : N.Context n) (r k : Nat) → N.Typ Γ (step r k) (Tree.branch (state r k))
step-typed Γ r k = subst (N.Typ Γ (step r k)) (sym (branch-exact r k))
  (N.abstraction (C.choice-sorted Γ r (suc k))
    (N.abstraction (C.choice-sorted (N.extend Γ (state r k)) r (suc k))
      (C.map-typed r (suc k) (suc k) (advance k)
        (subst (N.Typ (N.extend (N.extend Γ (state r k)) (state r k)) (R.var fzero))
          (C.choice-rename fsuc r (suc k)) (N.lookup-var fzero)))))

classify : (r bound : Nat) → N.Term n → N.Term n
classify r k t = Tree.fold t (state r k) (C.selector r (suc k) fzero) (step r k)
classify-typed : {Γ : N.Context n} {t : N.Term n} (r k : Nat)
  → N.Typ Γ t (Tree.code-type (input-rank r k)) → N.Typ Γ (classify r k t) (state r k)
classify-typed {Γ = Γ} r k ht = Tree.fold-typed (input-rank r k) ht
  (C.choice-sorted Γ r (suc k)) (C.selector-typed Γ r (suc k) fzero) (step-typed Γ r k)
dispatch : (r bound : Nat) → N.Term n → N.Term n → (Fin (suc bound) → N.Term n) → N.Term n
dispatch r k t X xs = C.eliminate (suc k) (classify r k t) X xs
dispatch-typed : {Γ : N.Context n} {t X : N.Term n} (r k : Nat) (xs : Fin (suc k) → N.Term n)
  → N.Typ Γ t (Tree.code-type (input-rank r k)) → N.Typ Γ X (R.U r)
  → ((i : Fin (suc k)) → N.Typ Γ (xs i) X) → N.Typ Γ (dispatch r k t X xs) X
dispatch-typed r k xs ht hX hxs = C.eliminate-typed r (suc k) xs (classify-typed r k ht) hX hxs
-- Rank zero choices select types at ANY specified universe label q.
dispatch-types : {Γ : N.Context n} {t : N.Term n} (q k : Nat) (xs : Fin (suc k) → N.Term n)
  → N.Typ Γ t (Tree.code-type (input-rank zero k))
  → ((i : Fin (suc k)) → N.Typ Γ (xs i) (R.U q))
  → N.Typ Γ (dispatch zero k t (R.U q) xs) (R.U q)
dispatch-types q k xs ht hxs = dispatch-typed zero k xs ht (N.universe q) hxs

step-telescope : (r k : Nat) → T.Telescope n
  (input-rank r k St.∷ input-rank r k St.∷ St.[]) (input-rank r k)
step-telescope r k = T.bind (state r k) (T.bind (state r k) (T.end (state r k)))
step-eliminate-beta : (r k : Nat) (l t X : N.Term n) (xs : Fin (suc k) → N.Term n)
  → R.Steps (C.eliminate (suc k) (R.app (R.app (step r k) l) t) X xs)
      (C.eliminate (suc k) t X (λ i → xs (advance k i)))
step-eliminate-beta r k l t X xs = R.steps-trans
  (C.apply-steps (suc k) xs (R.steps-app first R.done))
  (C.map-beta r (suc k) (suc k) (advance k) (R.var fzero)
    (F.filled (step-telescope r k) R.var args) X xs)
  where
  args : Fin 2 → N.Term _
  args i = R.caseFin i l (λ _ → t)
  first : R.Steps (R.app (R.app (step r k) l) t)
    (R.replace (F.filled (step-telescope r k) R.var args)
      (C.map r (suc k) (suc k) (advance k) (R.var fzero)))
  first = subst (λ e → R.Steps e (R.replace (F.filled (step-telescope r k) R.var args)
      (C.map r (suc k) (suc k) (advance k) (R.var fzero))))
    (cong (λ e → R.app (R.app e l) t) (Algebra.replace-id (step r k)))
    (F.fold-beta (step-telescope r k)
      (C.map r (suc k) (suc k) (advance k) (R.var fzero)) R.var args)

body-beta : (r k number : Nat) (X : N.Term n) (xs : Fin (suc k) → N.Term n)
  → R.Steps
    (C.eliminate (suc k) (Tree.body (D.number number) (C.selector r (suc k) fzero) (step r k)) X xs)
    (xs (index k number))
body-beta r k zero X xs = C.selector-beta r (suc k) fzero X xs
body-beta r k (suc number) X xs = R.steps-trans
  (step-eliminate-beta r k (C.selector r (suc k) fzero)
    (Tree.body (D.number number) (C.selector r (suc k) fzero) (step r k)) X xs)
  (body-beta r k number X (λ i → xs (advance k i)))
number-beta : (r k number : Nat) (X : N.Term n) (xs : Fin (suc k) → N.Term n)
  → R.Steps (dispatch r k (Tree.encode (input-rank r k) (D.number number)) X xs)
      (xs (index k number))
number-beta r k number X xs = R.steps-trans
  (C.apply-steps (suc k) xs (R.steps-app
    (Tree.fold-beta (input-rank r k) (D.number number) (state r k) (C.selector r (suc k) fzero) (step r k)) R.done))
  (body-beta r k number X xs)

index-successor : (k j : Nat) → index (suc k) (suc j) ≡ fsuc (index k j)
index-successor k zero = refl
index-successor k (suc j) = cong (advance (suc k)) (index-successor k j)
index-bounded : (k : Nat) (i : Fin (suc k)) → index k (St.index i) ≡ i
index-bounded zero i = St.fin-cases (λ i → index zero (St.index i) ≡ i) i refl (λ ())
index-bounded (suc k) i = St.fin-cases (λ i → index (suc k) (St.index i) ≡ i) i refl
  (λ j → index-successor k (St.index j) ∙ cong fsuc (index-bounded k j))
tag-beta : (r k : Nat) (i : Fin (suc k)) (X : N.Term n) (xs : Fin (suc k) → N.Term n)
  → R.Steps (dispatch r k (Tree.encode (input-rank r k) (D.number (St.index i))) X xs) (xs i)
tag-beta r k i X xs = subst (R.Steps _) (cong xs (index-bounded k i))
  (number-beta r k (St.index i) X xs)

step-eliminate-beta-sub : (r k : Nat) (σ : Fin m → N.Term n)
  (l t X : N.Term n) (xs : Fin (suc k) → N.Term n)
  → R.Steps (C.eliminate (suc k) (R.app (R.app (R.replace σ (step r k)) l) t) X xs)
      (C.eliminate (suc k) t X (λ i → xs (advance k i)))
step-eliminate-beta-sub r k σ l t X xs = R.steps-trans
  (C.apply-steps (suc k) xs (R.steps-app
    (F.fold-beta (step-telescope r k) (C.map r (suc k) (suc k) (advance k) (R.var fzero))
      σ (λ i → R.caseFin i l (λ _ → t))) R.done))
  (C.map-beta r (suc k) (suc k) (advance k) (R.var fzero)
    (F.filled (step-telescope r k) σ (λ i → R.caseFin i l (λ _ → t))) X xs)
