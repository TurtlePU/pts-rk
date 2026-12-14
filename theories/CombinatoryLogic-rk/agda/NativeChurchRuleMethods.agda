{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchRuleMethods where

-- Compile an ACTUAL finite first-order constructor schema to its dependent
-- native method type, and form the indexed Church proof family over a finite
-- schema list. All ranks and original typing derivations are constructed here.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as Stages
import ChurchRuleSyntax as Rule
import NativeChurchPatterns as Pattern
import NativeChurchTree as Tree
import NativeTyping as N
import NativeSubstitution as Sub
import NativeLeibniz as L
import BoundedReduction as R
private variable n k q : Nat

scope : Nat → Nat → Nat
scope zero n = n
scope (suc k) n = suc (scope k n)
context : (r k : Nat) → N.Context n → N.Context (scope k n)
context r zero Γ = Γ
context r (suc k) Γ = N.extend (context r k Γ) (Tree.code-type r)
shift : (k : Nat) → N.Term n → N.Term (scope k n)
shift zero t = t
shift (suc k) t = R.shift (shift k t)
slot : {k : Nat} → Fin k → Fin (scope k n)
slot {k = zero} ()
slot {k = suc k} i = Stages.fin-cases (λ _ → Fin (scope (suc k) _)) i fzero (λ j → fsuc (slot j))

slot-typed : (Γ : N.Context n) (r k : Nat) (i : Fin k)
  → N.Typ (context r k Γ) (R.var (slot i)) (Tree.code-type r)
slot-typed Γ r zero ()
slot-typed Γ r (suc k) i = Stages.fin-cases
  (λ i → N.Typ (context r (suc k) Γ) (R.var (slot i)) (Tree.code-type r)) i
  (N.lookup-var fzero) (λ j → Sub.weakening (slot-typed Γ r k j))

predicate : Nat → Nat → N.Term n
predicate r q = L.motive q (Tree.code-type r)
predicate-shift : {Γ : N.Context n} {P : N.Term n} (r q k : Nat)
  → N.Typ Γ P (predicate r q) → N.Typ (context r k Γ) (shift k P) (predicate r q)
predicate-shift r q zero hP = hP
predicate-shift r q (suc k) hP = L.weaken-arrow (predicate-shift r q k hP)

arrows : (k : Nat) → (Fin k → N.Term n) → N.Term n → N.Term n
arrows zero A Z = Z
arrows (suc k) A Z = L.arrow (A fzero) (arrows k (λ i → A (fsuc i)) Z)
arrow-rank : (k : Nat) → (Fin k → Nat) → Nat → Nat
arrow-rank zero rs q = q
arrow-rank (suc k) rs q = max (suc (rs fzero)) (arrow-rank k (λ i → rs (fsuc i)) q)
arrows-sorted : {Γ : N.Context n} {Z : N.Term n} (k : Nat) (A : Fin k → N.Term n) (rs : Fin k → Nat)
  → ((i : Fin k) → N.Typ Γ (A i) (R.U (rs i))) → N.Typ Γ Z (R.U q)
  → N.Typ Γ (arrows k A Z) (R.U (arrow-rank k rs q))
arrows-sorted zero A rs hs hZ = hZ
arrows-sorted (suc k) A rs hs hZ = L.arrow-sorted (hs fzero)
  (arrows-sorted k (λ i → A (fsuc i)) (λ i → rs (fsuc i)) (λ i → hs (fsuc i)) hZ)

quantify : (r k : Nat) → N.Term (scope k n) → N.Term n
quantify r zero A = A
quantify r (suc k) A = quantify r k (R.pi (Tree.code-type r) A)
quantifier-rank : Nat → Nat → Nat → Nat
quantifier-rank r zero q = q
quantifier-rank r (suc k) q = quantifier-rank r k (max (suc (Tree.code-rank r)) q)
quantify-sorted : {Γ : N.Context n} (r k : Nat) {A : N.Term (scope k n)}
  → N.Typ (context r k Γ) A (R.U q)
  → N.Typ Γ (quantify r k A) (R.U (quantifier-rank r k q))
quantify-sorted r zero hA = hA
quantify-sorted {Γ = Γ} r (suc k) hA = quantify-sorted r k
  (N.product (Tree.code-sorted (context r k Γ) r) hA)

assertion : (r : Nat) (k : Nat) → N.Term n → Rule.Pattern k → N.Term (scope k n)
assertion r k P p = R.app (shift k P) (Pattern.compile r (λ i → R.var (slot i)) p)
assertion-sorted : {Γ : N.Context n} {P : N.Term n} (r q k : Nat)
  → N.Typ Γ P (predicate r q) → (p : Rule.Pattern k)
  → N.Typ (context r k Γ) (assertion r k P p) (R.U q)
assertion-sorted {Γ = Γ} r q k hP p = L.arrow-apply (predicate-shift r q k hP)
  (Pattern.typed r (λ i → R.var (slot i)) (slot-typed Γ r k) p)

method : Nat → Rule.Rule → N.Term n → N.Term n
method r schema P = quantify r (Rule.variables schema)
  (arrows (Rule.premises schema) (λ i → assertion r (Rule.variables schema) P (Rule.premise schema i))
    (assertion r (Rule.variables schema) P (Rule.conclusion schema)))
method-rank : Nat → Nat → Rule.Rule → Nat
method-rank r q schema = quantifier-rank r (Rule.variables schema)
  (arrow-rank (Rule.premises schema) (λ _ → q) q)
method-sorted : {Γ : N.Context n} {P : N.Term n} (r q : Nat) (schema : Rule.Rule)
  → N.Typ Γ P (predicate r q)
  → N.Typ Γ (method r schema P) (R.U (method-rank r q schema))
method-sorted r q schema hP = quantify-sorted r (Rule.variables schema)
  (arrows-sorted (Rule.premises schema)
    (λ i → assertion r (Rule.variables schema) _ (Rule.premise schema i)) (λ _ → q)
    (λ i → assertion-sorted r q (Rule.variables schema) hP (Rule.premise schema i))
    (assertion-sorted r q (Rule.variables schema) hP (Rule.conclusion schema)))

proof-type : (r q : Nat) (rules : Fin k → Rule.Rule) → N.Term n → N.Term n
proof-type {k = k} r q rules J = R.pi (predicate r q)
  (arrows k (λ i → method r (rules i) (R.var fzero)) (R.app (R.var fzero) (R.shift J)))
proof-rank : (r q : Nat) → (Fin k → Rule.Rule) → Nat
proof-rank {k = k} r q rules = max (suc (L.predicate-rank (Tree.code-rank r)))
  (arrow-rank k (λ i → method-rank r q (rules i)) q)
proof-sorted : {Γ : N.Context n} {J : N.Term n} (r q : Nat) (rules : Fin k → Rule.Rule)
  → N.Typ Γ J (Tree.code-type r)
  → N.Typ Γ (proof-type r q rules J) (R.U (proof-rank r q rules))
proof-sorted {k = k} {Γ = Γ} r q rules hJ = N.product (L.motive-sorted q (Tree.code-sorted Γ r))
  (arrows-sorted k (λ i → method r (rules i) (R.var fzero)) (λ i → method-rank r q (rules i))
    (λ i → method-sorted r q (rules i) (N.lookup-var fzero))
    (L.arrow-apply (N.lookup-var fzero) (Sub.weakening hJ)))
