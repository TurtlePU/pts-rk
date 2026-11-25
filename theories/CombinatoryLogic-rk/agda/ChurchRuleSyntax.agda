{-# OPTIONS --cubical --safe --guardedness #-}
module ChurchRuleSyntax where

-- Finite first-order rule schemas over the explicit two-constructor data
-- carrier. The premises are genuine recursive derivations, never semantic
-- equalities or a hypothesis that the desired target result already holds.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import CombinatoryDataTree as D

data Pattern (n : Nat) : Set where
  free : Fin n → Pattern n
  leaf : Pattern n
  node : Pattern n → Pattern n → Pattern n

value : ∀ {n} → (Fin n → D.Tree) → Pattern n → D.Tree
value σ (free i) = σ i
value σ leaf = D.leaf
value σ (node l r) = D.node (value σ l) (value σ r)

literal : ∀ {n} → D.Tree → Pattern n
literal D.leaf = leaf
literal (D.node l r) = node (literal l) (literal r)

record Rule : Set where
  constructor rule
  field
    variables premises : Nat
    premise : Fin premises → Pattern variables
    conclusion : Pattern variables
open Rule public

data Derivation {k : Nat} (rules : Fin k → Rule) : D.Tree → Set where
  apply : (i : Fin k) (σ : Fin (variables (rules i)) → D.Tree)
    → ((j : Fin (premises (rules i))) → Derivation rules (value σ (premise (rules i) j)))
    → Derivation rules (value σ (conclusion (rules i)))
