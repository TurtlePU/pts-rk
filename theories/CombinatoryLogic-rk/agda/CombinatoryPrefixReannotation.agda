{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryPrefixReannotation where

-- Computational output reannotation of a fixed head and argument prefix.
-- Every recursive call uses the original proper SNOC prefix, including the
-- two calls which construct its domain/family metadata at different heads.
-- No QIIRT value, native syntax, typing proof or normalizer is consulted.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Maybe using (Maybe; just; nothing)
open import Cubical.Data.Unit using (Unit)
import CatalogueBasis as Basis
import CatalogueStages as Stages
import CombinatoryAnnotatedCode as A
open A.Syntax A.CatalogueAtom public using (Code)
private module T = A.Syntax A.CatalogueAtom

private
  variable n : Nat

  FinCases : (n : Nat) → (P : Fin n → Set) → Fin n → Set
  FinCases zero P i = Unit
  FinCases (suc n) P i = P fzero → (∀ j → P (fsuc j)) → P i

  fin-cases : ∀ {n} (P : Fin n → Set) (i : Fin n) → FinCases n P i
  fin-cases P fzero z s = z
  fin-cases P (fsuc i) z s = s i

last-index : (n : Nat) → Fin (suc n)
last-index zero = fzero
last-index (suc n) = fsuc (last-index n)

below-index : ∀ {n} (k : Fin (suc n)) → Fin (Stages.index k) → Fin n
below-index {zero} k = fin-cases (λ k → Fin (Stages.index k) → Fin zero) k (λ ()) (λ ())
below-index {suc n} k = fin-cases (λ k → Fin (Stages.index k) → Fin (suc n)) k (λ ())
  (λ q i → fin-cases (λ _ → Fin (suc n)) i fzero (λ j → fsuc (below-index q j)))

position : (bound offset : Nat) → Maybe (Fin bound)
position zero offset = nothing
position (suc bound) zero = just fzero
position (suc bound) (suc offset) = Stages.map-maybe fsuc (position bound offset)

data Head : Set where
  original : Basis.Atom → Head
  scheme : Stages.Scheme → Head

data Classifier : Set where
  original-type : Basis.Atom → Classifier
  prefix-sort : (h : Basis.Atom) → Fin (suc (Stages.arity h)) → Nat → Classifier

classifier : Head → Classifier
classifier (original h) = original-type h
classifier (scheme (Stages.full h e)) = prefix-sort h e
  (Stages.suffix-rank (Stages.domain-ranks h) (Stages.tail-rank h) e)
classifier (scheme (Stages.sort-tail h k e d)) = prefix-sort h (Stages.prefix-index k e)
  (Stages.suffix-rank (Stages.take-ranks (Stages.domain-ranks h) k) zero e)
classifier (scheme (Stages.domain-prefix h j e)) = prefix-sort h (Stages.domain-prefix-index j e)
  (Stages.suffix-rank (Stages.domain-prefix-ranks (Stages.domain-ranks h) j)
    (Stages.domain-rank (Stages.domain-ranks h) j) e)

arity : Classifier → Nat
arity (original-type h) = Stages.arity h
arity (prefix-sort h k d) = Stages.index k

ranks : (c : Classifier) → Stages.Ranks (arity c)
ranks (original-type h) = Stages.domain-ranks h
ranks (prefix-sort h k d) = Stages.take-ranks (Stages.domain-ranks h) k

tail-rank : Classifier → Nat
tail-rank (original-type h) = Stages.tail-rank h
tail-rank (prefix-sort h k d) = zero

label : Head → A.CatalogueAtom
label (original (Basis.K a b)) = A.base (A.K a b)
label (original (Basis.P a b)) = A.base (A.P a b)
label (original (Basis.S a b c)) = A.base (A.S a b c)
label (original (Basis.I1 a)) = A.I1 a
label (original (Basis.I6 a b)) = A.I6 a b
label (original (Basis.I7 a b)) = A.I7 a b
label (original (Basis.P3 a b c)) = A.P3 a b c
label (scheme s) = A.stage s

domain : (c : Classifier) → Fin (arity c) → Head
domain (original-type h) j = scheme (Stages.domain-prefix h j (last-index (Stages.index j)))
domain (prefix-sort h k d) j = scheme
  (Stages.domain-prefix h (below-index k j) (last-index (Stages.index (below-index k j))))

family : (c : Classifier) → Fin (arity c) → Head
family (original-type h) j = scheme (Stages.full h (fsuc j))
family (prefix-sort h k d) j = scheme (Stages.sort-tail h k (fsuc j) d)

data Arguments (n : Nat) : Set where
  empty : Arguments n
  snoc : Arguments n → Code n → Arguments n

length : Arguments n → Nat
length empty = zero
length (snoc xs x) = suc (length xs)

choose : ∀ {X Y : Set} → Maybe X → (X → Maybe Y) → Maybe Y
choose nothing f = nothing
choose (just x) f = f x

join : (a b : Nat) → Maybe (Code n) → Maybe (Code n) → Maybe (Code n) → Code n → Maybe (Code n)
join a b (just D) (just E) (just f) x = just (T.application a b D E f x)
join a b _ _ _ x = nothing

annotate : Head → Arguments n → Maybe (Code n)
annotate h empty = just (T.atom (label h))
annotate h (snoc xs x) = choose (position (arity (classifier h)) (length xs)) (λ j → join
  (Stages.domain-rank (ranks (classifier h)) j)
  (Stages.suffix-rank (ranks (classifier h)) (tail-rank (classifier h)) (fsuc j))
  (annotate (domain (classifier h) j) xs) (annotate (family (classifier h) j) xs) (annotate h xs) x)

-- The returned tree computes solely from h and xs. A valid-prefix proof is
-- used only to rule out the parser's failure branch in annotate-exact.
extract : Code n → Maybe (Code n) → Code n
extract d (just t) = t
extract d nothing = d

annotated : Head → Arguments n → Code n
annotated h xs = extract (T.atom (label h)) (annotate h xs)

