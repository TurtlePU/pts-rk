{-# OPTIONS --cubical --safe --guardedness #-}
module NativeFiniteChoiceSize where

-- Exact annotated-native node counts. Every lambda annotation is counted.
-- These bounds concern generated syntax, not evaluation time or bit cost.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc; nodes; _+_; _·_)
open import Cubical.Tactics.NatSolver
import CatalogueStages as St
import NativeTyping as N
import NativeLeibniz as Arrow
import NativeChurchChoice as C
import NativeFiniteChoicePrograms as Extract
import NativeFiniteChoiceTables as Tables
import NativeTelescopeFold as F
import NativeCatalogueTelescope as T
import RawSizeBounds as Size
import BoundedReduction as R
private variable n k r : Nat

close-cost : Nat → Nat → Nat → Nat
close-cost zero annotation body = body
close-cost (suc k) annotation body = suc (annotation + close-cost k annotation body)
choice-cost : Nat → Nat
choice-cost k = suc (1 + close-cost k 1 1)
run-cost : (k : Nat) → Nat → (Fin k → Nat) → Nat
run-cost zero head branches = head
run-cost (suc k) head branches = run-cost k (suc (head + branches fzero)) (λ i → branches (fsuc i))
uniform-run-cost : Nat → Nat → Nat → Nat
uniform-run-cost zero head branch = head
uniform-run-cost (suc k) head branch = uniform-run-cost k (suc (head + branch)) branch

raise-size : {rs : St.Ranks k} (ts : T.Telescope n rs r) (t : N.Term n)
  → nodes (C.raise ts t) ≡ nodes t
raise-size (T.end A) t = refl
raise-size (T.bind A ts) t = raise-size ts (R.shift t) ∙ Size.nodes-rename fsuc t
close-branches-size : (r k : Nat) (X : N.Term n) (body : N.Term (F.scope k n))
  → nodes (F.close (C.branches r k X) body) ≡ close-cost k (nodes X) (nodes body)
close-branches-size r zero X body = refl
close-branches-size r (suc k) X body = cong (λ z → suc (nodes X + z))
  (close-branches-size r k (R.shift X) body
    ∙ cong (λ z → close-cost k z (nodes body)) (Size.nodes-rename fsuc X))
close-size : (r k : Nat) (body : N.Term (F.scope k (suc n)))
  → nodes (F.close (C.telescope r k) body) ≡ suc (1 + close-cost k 1 (nodes body))
close-size r k body = cong (λ z → suc (1 + z)) (close-branches-size r k (R.var fzero) body)
argument-size : (k : Nat) (i : Fin k) → nodes (C.argument {n = n} k i) ≡ 1
argument-size {n = n} (suc k) i = St.fin-cases
  (λ i → nodes (C.argument {n = n} (suc k) i) ≡ 1) i
  (raise-size (C.branches zero k (R.var fzero)) (R.var fzero)) (argument-size k)
selector-size : (r k : Nat) (i : Fin k) → nodes (C.selector {n = n} r k i) ≡ choice-cost k
selector-size r k i = close-size r k (C.argument k i)
  ∙ cong (λ z → suc (1 + close-cost k 1 z)) (argument-size k i)
cases-size : (k : Nat) (X : N.Term n) → nodes (C.cases k X) ≡ close-cost k (nodes X) (nodes X)
cases-size zero X = refl
cases-size (suc k) X = cong (λ z → suc (nodes X + z))
  (Size.nodes-rename fsuc (C.cases k X) ∙ cases-size k X)
choice-size : (r k : Nat) → nodes (C.choice {n = n} r k) ≡ choice-cost k
choice-size r k = cong (λ z → suc (1 + z)) (cases-size k (R.var fzero))
last-size : (r k : Nat) (X : N.Term n) → nodes (F.last-type (C.branches r k X)) ≡ nodes X
last-size r k X = cong nodes (C.last-exact r k X) ∙ raise-size (C.branches r k X) X

apply-size : (k : Nat) (f : N.Term n) (xs : Fin k → N.Term n)
  → nodes (C.apply k f xs) ≡ run-cost k (nodes f) (λ i → nodes (xs i))
apply-size zero f xs = refl
apply-size (suc k) f xs = apply-size k (R.app f (xs fzero)) (λ i → xs (fsuc i))
apply-uniform : (k : Nat) (f : N.Term n) (xs : Fin k → N.Term n) (branch : Nat)
  → ((i : Fin k) → nodes (xs i) ≡ branch)
  → nodes (C.apply k f xs) ≡ uniform-run-cost k (nodes f) branch
apply-uniform zero f xs branch e = refl
apply-uniform (suc k) f xs branch e =
  apply-uniform k (R.app f (xs fzero)) (λ i → xs (fsuc i)) branch (λ i → e (fsuc i))
  ∙ cong (λ z → uniform-run-cost k (suc (nodes f + z)) branch) (e fzero)

map-cost : Nat → Nat → Nat → Nat
map-cost k l input = suc (1 + close-cost l 1 (uniform-run-cost k (suc (input + 1)) 1))
map-body-size : (r k l : Nat) (table : Fin k → Fin l) (c : N.Term n)
  → nodes (C.map-body r k l table c) ≡ uniform-run-cost k (suc (nodes c + 1)) 1
map-body-size r k l table c = apply-uniform k _ _ 1 (λ i → argument-size l (table i))
  ∙ cong (λ z → uniform-run-cost k z 1)
    (cong₂ (λ c X → suc (c + X)) (raise-size (C.telescope r l) c) (last-size r l (R.var fzero)))
map-size : (r k l : Nat) (table : Fin k → Fin l) (c : N.Term n)
  → nodes (C.map r k l table c) ≡ map-cost k l (nodes c)
map-size r k l table c = close-size r l (C.map-body r k l table c)
  ∙ cong (λ z → suc (1 + close-cost l 1 z)) (map-body-size r k l table c)
unary-cost : Nat → Nat → Nat
unary-cost k l = suc (choice-cost k + map-cost k l 1)
unary-size : (r k l : Nat) (table : Fin k → Fin l)
  → nodes (Tables.unary-program {n = n} r k l table) ≡ unary-cost k l
unary-size r k l table = cong₂ (λ a b → suc (a + b)) (choice-size r k)
  (map-size r k l table (R.var fzero))

binary-cost : Nat → Nat → Nat → Nat → Nat → Nat
binary-cost k l q c d = suc (1 + close-cost q 1
  (uniform-run-cost k (suc (c + 1)) (uniform-run-cost l (suc (d + 1)) 1)))
binary-body-size : (r k l q : Nat) (table : Fin k → Fin l → Fin q) (c d : N.Term n)
  → nodes (Tables.binary-body r k l q table c d)
    ≡ uniform-run-cost k (suc (nodes c + 1)) (uniform-run-cost l (suc (nodes d + 1)) 1)
binary-body-size r k l q table c d = apply-uniform k _ _
    (uniform-run-cost l (suc (nodes d + 1)) 1)
    (λ i → apply-uniform l _ _ 1 (λ j → argument-size q (table i j))
      ∙ cong (λ z → uniform-run-cost l z 1)
        (cong₂ (λ d X → suc (d + X)) (raise-size (C.telescope r q) d) (last-size r q (R.var fzero))))
  ∙ cong (λ z → uniform-run-cost k z (uniform-run-cost l (suc (nodes d + 1)) 1))
    (cong₂ (λ c X → suc (c + X)) (raise-size (C.telescope r q) c) (last-size r q (R.var fzero)))
binary-size : (r k l q : Nat) (table : Fin k → Fin l → Fin q) (c d : N.Term n)
  → nodes (Tables.binary r k l q table c d) ≡ binary-cost k l q (nodes c) (nodes d)
binary-size r k l q table c d = close-size r q (Tables.binary-body r k l q table c d)
  ∙ cong (λ z → suc (1 + close-cost q 1 z)) (binary-body-size r k l q table c d)
binary-program-cost : Nat → Nat → Nat → Nat
binary-program-cost k l q = suc (choice-cost k + suc (choice-cost l + binary-cost k l q 1 1))
binary-program-size : (r k l q : Nat) (table : Fin k → Fin l → Fin q)
  → nodes (Tables.binary-program {n = n} r k l q table) ≡ binary-program-cost k l q
binary-program-size r k l q table = cong₂ (λ a b → suc (a + b)) (choice-size r k)
  (cong₂ (λ a b → suc (a + b)) (choice-size r l)
    (binary-size r k l q table (R.var (fsuc fzero)) (R.var fzero)))

extract-cost : (k : Nat) → Nat → (Fin k → Nat) → Nat
extract-cost k target entries = suc (choice-cost k + run-cost k (suc (1 + target)) entries)
extract-size : (r k : Nat) (A : N.Term n) (entries : Fin k → N.Term n)
  → nodes (Extract.extract-program r k A entries) ≡ extract-cost k (nodes A) (λ i → nodes (entries i))
extract-size r k A entries = cong₂ (λ a b → suc (a + b)) (choice-size r k)
  (apply-size k _ _
    ∙ cong₂ (run-cost k) (cong (λ z → suc (1 + z)) (Size.nodes-rename fsuc A))
      (funExt λ i → Size.nodes-rename fsuc (entries i)))

private
  as : (A : Set) → A → A
  as A x = x
  run-step : (k head first rest : Nat)
    → suc (head + first) + k + rest ≡ head + suc k + (first + rest)
  run-step k head first rest = solveℕ!
  extract-step : (k target entries : Nat)
    → suc ((2 · k + 3) + (suc (1 + target) + k + entries)) ≡ 6 + 3 · k + target + entries
  extract-step k target entries = solveℕ!

sum : (k : Nat) → (Fin k → Nat) → Nat
sum zero entries = zero
sum (suc k) entries = entries fzero + sum k (λ i → entries (fsuc i))
close-cost-form : (k annotation body : Nat)
  → close-cost k annotation body ≡ k + k · annotation + body
close-cost-form zero annotation body = refl
close-cost-form (suc k) annotation body =
  cong (λ z → suc (annotation + z)) (close-cost-form k annotation body) ∙ as (suc (annotation + (k + k · annotation + body)) ≡ suc k + suc k · annotation + body) solveℕ!
uniform-cost-form : (k head branch : Nat)
  → uniform-run-cost k head branch ≡ head + k · (1 + branch)
uniform-cost-form zero head branch = solveℕ!
uniform-cost-form (suc k) head branch = uniform-cost-form k (suc (head + branch)) branch ∙ as (suc (head + branch) + k · (1 + branch) ≡ head + suc k · (1 + branch)) solveℕ!
run-cost-form : (k head : Nat) (entries : Fin k → Nat)
  → run-cost k head entries ≡ head + k + sum k entries
run-cost-form zero head entries = solveℕ!
run-cost-form (suc k) head entries = run-cost-form k (suc (head + entries fzero)) (λ i → entries (fsuc i))
  ∙ run-step k head (entries fzero) (sum k (λ i → entries (fsuc i)))
choice-cost-form : (k : Nat) → choice-cost k ≡ 2 · k + 3
choice-cost-form k = cong (λ z → suc (1 + z)) (close-cost-form k 1 1) ∙ as (suc (1 + (k + k · 1 + 1)) ≡ 2 · k + 3) solveℕ!
map-cost-form : (k l input : Nat) → map-cost k l input ≡ input + 4 + 2 · k + 2 · l
map-cost-form k l input = cong (λ z → suc (1 + close-cost l 1 z))
    (uniform-cost-form k (suc (input + 1)) 1)
  ∙ cong (λ z → suc (1 + z)) (close-cost-form l 1 (suc (input + 1) + k · (1 + 1)))
  ∙ as (suc (1 + (l + l · 1 + (suc (input + 1) + k · (1 + 1)))) ≡ input + 4 + 2 · k + 2 · l) solveℕ!
unary-cost-form : (k l : Nat) → unary-cost k l ≡ 9 + 4 · k + 2 · l
unary-cost-form k l = cong₂ (λ a b → suc (a + b)) (choice-cost-form k) (map-cost-form k l 1) ∙ as (suc ((2 · k + 3) + (1 + 4 + 2 · k + 2 · l)) ≡ 9 + 4 · k + 2 · l) solveℕ!
binary-cost-form : (k l q c d : Nat)
  → binary-cost k l q c d ≡ c + 4 + 2 · q + k · (d + 3 + 2 · l)
binary-cost-form k l q c d =
  cong (λ branch → suc (1 + close-cost q 1 (uniform-run-cost k (suc (c + 1)) branch)))
    (uniform-cost-form l (suc (d + 1)) 1)
  ∙ cong (λ body → suc (1 + close-cost q 1 body))
    (uniform-cost-form k (suc (c + 1)) (suc (d + 1) + l · (1 + 1)))
  ∙ cong (λ body → suc (1 + body))
    (close-cost-form q 1 (suc (c + 1) + k · (1 + (suc (d + 1) + l · (1 + 1)))))
  ∙ as (suc (1 + (q + q · 1 + (suc (c + 1) + k · (1 + (suc (d + 1) + l · (1 + 1)))))) ≡ c + 4 + 2 · q + k · (d + 3 + 2 · l)) solveℕ!
binary-program-cost-form : (k l q : Nat)
  → binary-program-cost k l q ≡ 13 + 6 · k + 2 · l + 2 · q + 2 · k · l
binary-program-cost-form k l q = cong₂ (λ a b → suc (a + b)) (choice-cost-form k)
  (cong₂ (λ a b → suc (a + b)) (choice-cost-form l) (binary-cost-form k l q 1 1)) ∙ as (suc ((2 · k + 3) + suc ((2 · l + 3) + (1 + 4 + 2 · q + k · (1 + 3 + 2 · l)))) ≡ 13 + 6 · k + 2 · l + 2 · q + 2 · k · l) solveℕ!
extract-cost-form : (k target : Nat) (entries : Fin k → Nat)
  → extract-cost k target entries ≡ 6 + 3 · k + target + sum k entries
extract-cost-form k target entries = cong₂ (λ a b → suc (a + b)) (choice-cost-form k)
  (run-cost-form k (suc (1 + target)) entries) ∙ extract-step k target (sum k entries)

selector-nodes : (r k : Nat) (i : Fin k)
  → nodes (C.selector {n = n} r k i) ≡ 2 · k + 3
selector-nodes r k i = selector-size r k i ∙ choice-cost-form k
choice-nodes : (r k : Nat) → nodes (C.choice {n = n} r k) ≡ 2 · k + 3
choice-nodes r k = choice-size r k ∙ choice-cost-form k
unary-nodes : (r k l : Nat) (table : Fin k → Fin l)
  → nodes (Tables.unary-program {n = n} r k l table) ≡ 9 + 4 · k + 2 · l
unary-nodes r k l table = unary-size r k l table ∙ unary-cost-form k l
binary-nodes : (r k l q : Nat) (table : Fin k → Fin l → Fin q)
  → nodes (Tables.binary-program {n = n} r k l q table) ≡ 13 + 6 · k + 2 · l + 2 · q + 2 · k · l
binary-nodes r k l q table = binary-program-size r k l q table ∙ binary-program-cost-form k l q
extract-nodes : (r k : Nat) (A : N.Term n) (entries : Fin k → N.Term n)
  → nodes (Extract.extract-program r k A entries) ≡ 6 + 3 · k + nodes A + sum k (λ i → nodes (entries i))
extract-nodes r k A entries = extract-size r k A entries ∙ extract-cost-form k (nodes A) (λ i → nodes (entries i))

unary-type-nodes : (r k l : Nat)
  → nodes (Tables.unary-type {n = n} r k l) ≡ 7 + 2 · k + 2 · l
unary-type-nodes r k l = cong₂ (λ a b → suc (a + b)) (choice-nodes r k) (choice-nodes r l)
  ∙ as (suc ((2 · k + 3) + (2 · l + 3)) ≡ 7 + 2 · k + 2 · l) solveℕ!
binary-type-nodes : (r k l q : Nat)
  → nodes (Tables.binary-type {n = n} r k l q) ≡ 11 + 2 · k + 2 · l + 2 · q
binary-type-nodes r k l q = cong₂ (λ a b → suc (a + b)) (choice-nodes r k)
    (cong₂ (λ a b → suc (a + b)) (choice-nodes r l) (choice-nodes r q))
  ∙ as (suc ((2 · k + 3) + suc ((2 · l + 3) + (2 · q + 3))) ≡ 11 + 2 · k + 2 · l + 2 · q) solveℕ!
extract-type-nodes : (r k : Nat) (A : N.Term n)
  → nodes (Arrow.arrow (C.choice r k) A) ≡ 4 + 2 · k + nodes A
extract-type-nodes r k A = cong₂ (λ a b → suc (a + b)) (choice-nodes r k) (Size.nodes-rename fsuc A)
  ∙ arithmetic (nodes A)
  where
  arithmetic : (a : Nat) → suc ((2 · k + 3) + a) ≡ 4 + 2 · k + a
  arithmetic a = solveℕ!
