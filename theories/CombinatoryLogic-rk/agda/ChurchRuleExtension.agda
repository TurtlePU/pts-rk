{-# OPTIONS --cubical --safe --guardedness #-}
module ChurchRuleExtension where
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Nat.Base using (_+_)
import CatalogueStages as St
import ChurchRuleSyntax as R
import CombinatoryDataTree as D
open import CombinatoryImageRules using (Tuple; []; _∷_; lookup)
private variable k l : Nat

append : ∀ {A} → Tuple A k → Tuple A l → Tuple A (k + l)
append [] ys = ys
append (x ∷ xs) ys = x ∷ append xs ys
include : (l : Nat) → Fin k → Fin (k + l)
include {zero} l ()
include {suc k} l i = St.fin-cases (λ _ → Fin (suc k + l)) i fzero (λ j → fsuc (include l j))
right : (k : Nat) → Fin l → Fin (k + l)
right zero i = i
right (suc k) i = fsuc (right k i)

agrees : ∀ {A} (xs : Tuple A k) (ys : Tuple A l) (i : Fin k)
  → lookup (append xs ys) (include l i) ≡ lookup xs i
agrees [] ys ()
agrees (x ∷ xs) ys i = St.fin-cases
  (λ i → lookup (append (x ∷ xs) ys) (include _ i) ≡ lookup (x ∷ xs) i) i refl
  (λ j → agrees xs ys j)

Action : (rules : Fin k → R.Rule) → R.Rule → Set
Action rules schema = (σ : Fin (R.variables schema) → D.Tree)
  → ((j : Fin (R.premises schema)) → R.Derivation rules (R.value σ (R.premise schema j)))
  → R.Derivation rules (R.value σ (R.conclusion schema))

invoke : (rules : Fin k → R.Rule) (i : Fin k) (schema : R.Rule) → rules i ≡ schema → Action rules schema
invoke rules i schema p = subst (Action rules) p (R.apply i)

map : (rules : Fin k → R.Rule) (target : Fin l → R.Rule) (indices : Fin k → Fin l)
  → ((i : Fin k) → target (indices i) ≡ rules i)
  → {J : D.Tree} → R.Derivation rules J → R.Derivation target J
map rules target indices same (R.apply i σ ds) = invoke target (indices i) (rules i) (same i) σ
  (λ j → map rules target indices same (ds j))

extend : (xs : Tuple R.Rule k) (ys : Tuple R.Rule l) {J : D.Tree}
  → R.Derivation (lookup xs) J → R.Derivation (lookup (append xs ys)) J
extend {l = l} xs ys = map (lookup xs) (lookup (append xs ys)) (include l) (agrees xs ys)
