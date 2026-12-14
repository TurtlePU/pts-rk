{-# OPTIONS --cubical --safe --guardedness #-}
module NativeFiniteEnumeratedTables where

-- Compile actual operations on finite carriers. The result carrier may hold
-- an entire dependent value (rank, classifier and subject); no homogeneous
-- object-language result type is required for this code-to-code operation.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.FinData.Base using (toℕ)
open import Cubical.Data.FinData.Properties using (inj-toℕ)
import FiniteSubtypeEnumeration as E
import NativeChurchChoice as C
import NativeFiniteChoiceTables as T
import NativeTyping as N
import NativeAlgebra as Algebra
import NativeConfluence as Confluence
import BoundedReduction as R
private variable n : Nat

code : {A : Set} (r : Nat) → E.Enumeration A → A → N.Term n
code r e x = C.selector r (E.cardinality e) (E.encode e x)
code-typed : {A : Set} (Γ : N.Context n) (r : Nat) (e : E.Enumeration A) (x : A)
  → N.Typ Γ (code r e x) (C.choice r (E.cardinality e))
code-typed Γ r e x = C.selector-typed Γ r (E.cardinality e) (E.encode e x)

apply-beta : (k : Nat) (xs : Fin k → N.Term n) {c d : N.Term n}
  → N.Beta c d → N.Beta (C.apply k c xs) (C.apply k d xs)
apply-beta zero xs p = p
apply-beta (suc k) xs p = apply-beta k (λ i → xs (fsuc i)) (Algebra.beta-app p N.beta-refl)

-- Faithfulness concerns encoded selectors, not arbitrary native inhabitants.
-- The syntactic congruence observation below does not assert an ill-ranked
-- typed elimination: it is used only to distinguish original beta classes.
selector-beta-injective : (r k : Nat) (i j : Fin k)
  → N.Beta (C.selector {n = n} r k i) (C.selector r k j) → i ≡ j
selector-beta-injective r k i j p = inj-toℕ (Confluence.sort-injective
  (N.beta-trans (N.beta-sym (Confluence.steps-beta (C.selector-beta r k i (R.U zero) values)))
    (N.beta-trans (apply-beta k values (Algebra.beta-app p N.beta-refl))
      (Confluence.steps-beta (C.selector-beta r k j (R.U zero) values)))))
  where values = λ i → R.U (toℕ i)
code-beta-injective : {A : Set} (r : Nat) (e : E.Enumeration A) (x y : A)
  → N.Beta (code {n = n} r e x) (code r e y) → x ≡ y
code-beta-injective r e x y p = sym (E.decode-encode e x)
  ∙ cong (E.decode e) (selector-beta-injective r (E.cardinality e) (E.encode e x) (E.encode e y) p)
  ∙ E.decode-encode e y
code-beta-reflect : {A : Set} (r : Nat) (e : E.Enumeration A) {x y : A}
  → x ≡ y → N.Beta (code {n = n} r e x) (code r e y)
code-beta-reflect r e {x} p = subst (λ y → N.Beta (code r e x) (code r e y)) p N.beta-refl

module Unary {A B : Set} (r : Nat) (ea : E.Enumeration A) (eb : E.Enumeration B)
  (operation : A → B) where
  table : Fin (E.cardinality ea) → Fin (E.cardinality eb)
  table i = E.encode eb (operation (E.decode ea i))
  program : N.Term n
  program = T.unary-program r (E.cardinality ea) (E.cardinality eb) table
  type : N.Term n
  type = T.unary-type r (E.cardinality ea) (E.cardinality eb)
  rank : Nat
  rank = T.unary-rank r (E.cardinality ea) (E.cardinality eb)
  typed : (Γ : N.Context n) → N.Typ Γ program type
  typed Γ = T.unary-typed Γ r (E.cardinality ea) (E.cardinality eb) table
  sorted : (Γ : N.Context n) → N.Typ Γ type (R.U rank)
  sorted Γ = T.unary-sorted Γ r (E.cardinality ea) (E.cardinality eb)
  call-typed : {Γ : N.Context n} {c : N.Term n}
    → N.Typ Γ c (C.choice r (E.cardinality ea))
    → N.Typ Γ (R.app program c) (C.choice r (E.cardinality eb))
  call-typed = T.unary-call-typed r (E.cardinality ea) (E.cardinality eb) table
  computes : (x : A) → R.Steps (R.app program (code {n = n} r ea x)) (code r eb (operation x))
  computes x = subst (λ i → R.Steps (R.app program (code r ea x))
      (C.selector r (E.cardinality eb) i))
    (cong (λ x → E.encode eb (operation x)) (E.decode-encode ea x))
    (T.unary-selector-beta r (E.cardinality ea) (E.cardinality eb) table (E.encode ea x))

module Binary {A B D : Set} (r : Nat)
  (ea : E.Enumeration A) (eb : E.Enumeration B) (ed : E.Enumeration D)
  (operation : A → B → D) where
  table : Fin (E.cardinality ea) → Fin (E.cardinality eb) → Fin (E.cardinality ed)
  table i j = E.encode ed (operation (E.decode ea i) (E.decode eb j))
  program : N.Term n
  program = T.binary-program r (E.cardinality ea) (E.cardinality eb) (E.cardinality ed) table
  type : N.Term n
  type = T.binary-type r (E.cardinality ea) (E.cardinality eb) (E.cardinality ed)
  rank : Nat
  rank = T.binary-rank r (E.cardinality ea) (E.cardinality eb) (E.cardinality ed)
  typed : (Γ : N.Context n) → N.Typ Γ program type
  typed Γ = T.binary-program-typed Γ r (E.cardinality ea) (E.cardinality eb) (E.cardinality ed) table
  sorted : (Γ : N.Context n) → N.Typ Γ type (R.U rank)
  sorted Γ = T.binary-program-sorted Γ r (E.cardinality ea) (E.cardinality eb) (E.cardinality ed)
  call-typed : {Γ : N.Context n} {c d : N.Term n}
    → N.Typ Γ c (C.choice r (E.cardinality ea))
    → N.Typ Γ d (C.choice r (E.cardinality eb))
    → N.Typ Γ (R.app (R.app program c) d) (C.choice r (E.cardinality ed))
  call-typed = T.binary-call-typed r (E.cardinality ea) (E.cardinality eb) (E.cardinality ed) table
  computes : (x : A) (y : B)
    → R.Steps (R.app (R.app program (code {n = n} r ea x)) (code r eb y))
        (code r ed (operation x y))
  computes x y = subst (λ i → R.Steps (R.app (R.app program (code r ea x)) (code r eb y))
      (C.selector r (E.cardinality ed) i))
    (cong₂ (λ x y → E.encode ed (operation x y)) (E.decode-encode ea x) (E.decode-encode eb y))
    (T.binary-program-selectors r (E.cardinality ea) (E.cardinality eb) (E.cardinality ed)
      table (E.encode ea x) (E.encode eb y))
