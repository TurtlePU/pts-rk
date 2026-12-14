{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryBoundedAlgebra where

-- An actual algebra of finite delayed operations in bounded environments.
-- Every typing guard below is constructed in the independent six-rule
-- calculus. Contexts and substitution endpoints remain explicit throughout.
open import PTSPrelude
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
import CombinatoryExpansionTyping as E
import CombinatoryRawExpansionData as Raw
import CombinatoryRawAnnotatedData as A
import CombinatoryRawDelayedData as L
import CombinatoryBoundedContexts as B
open Raw using (Term)

Form : B.Context → Nat → Term → Set
Form c r A = B.Good c × B.Sorted c r A
Has : B.Context → Term → Nat → Term → Set
Has c t r A = Form c r A × B.Typed c t A
Sub : B.Context → B.Context → A.Terms → Set
Sub c d σ = B.Good c × B.Good d × B.Sub c d (L.at σ)
TypeEq : B.Context → Nat → Term → Nat → Term → Set
TypeEq c a A b C = Form c a A × Form c b C × B.Equal c A C
TermEq : B.Context → Term → Nat → Term → Term → Nat → Term → Set
TermEq c t a A u b C = Has c t a A × Has c u b C × B.Equal c t u
SubEqual : B.Context → A.Terms → A.Terms → Set
SubEqual c σ τ = ∀ {n} (Γ : E.Context n) (ν : Raw.Environment n) → B.Valid Γ ν c
  → (i : Nat) → E.Equal (Raw.read ν (L.at σ i)) (Raw.read ν (L.at τ i))
SubEq : B.Context → B.Context → A.Terms → A.Terms → Set
SubEq c d σ τ = Sub c d σ × Sub c d τ × SubEqual c σ τ

id : B.Context → A.Terms
id c = L.identity (B.entries c)
compose : A.Terms → A.Terms → A.Terms
compose σ τ = L.map (Raw.replace (L.at σ)) τ
weak : B.Context → A.Terms
weak = B.weak-images
singleton : B.Context → Term → A.Terms
singleton = B.singleton-images

universe : (c : B.Context) → B.Good c → (i : Nat) → Form c zero (Raw.universe i)
universe c g i = g , B.universe c i
product : ∀ {c a b A C} → Form c a A → Form (B.extend c a A) b C
  → Form c (max (suc a) b) (Raw.product A C)
product {c} {a} {b} {A} {C} p q = fst p , B.product {c = c} {a = a} {b = b} {A = A} {B = C} (snd p) (snd q)
decode : ∀ {c r t} → Has c t zero (Raw.universe r) → Form c r t
decode p = fst (fst p) , snd p
term-universe : (c : B.Context) → B.Good c → (i : Nat) → Has c (Raw.universe i) zero (Raw.universe zero)
term-universe c g i = universe c g zero , λ Γ ν v → E.universe i

empty : (c : B.Context) → B.Good c → Sub c B.empty A.nil
empty c g = g , tt , B.empty-sub c
identity : (c : B.Context) → B.Good c → Sub c c (id c)
identity c g = g , g , B.identity c
weakening : ∀ {c r A} → Form c r A → Sub (B.extend c r A) c (weak c)
weakening {c} {r} {A} p = p , fst p , B.weakening c r A
composition : ∀ {c d e σ τ} → Sub c d σ → Sub d e τ → Sub c e (compose σ τ)
composition {σ = σ} {τ = τ} h k = fst h , fst (snd k) , B.list-composition σ τ (snd (snd h)) (snd (snd k))
type-action : ∀ {c d r A σ} → Form d r A → Sub c d σ → Form c r (Raw.replace (L.at σ) A)
type-action {c} {d} {r} {A} {σ} p h = fst h , B.sorted-action {c = c} {d = d} {σ = L.at σ} {r = r} {A = A} (snd (snd h)) (snd p)
term-action : ∀ {c d r t A σ} → Has d t r A → Sub c d σ
  → Has c (Raw.replace (L.at σ) t) r (Raw.replace (L.at σ) A)
term-action {c} {d} {r} {t} {A} {σ} p h = type-action {c = c} {d = d} {r = r} {A = A} {σ = σ} (fst p) h ,
  B.typed-action {c = c} {d = d} {σ = L.at σ} {t = t} {A = A} (snd (snd h)) (snd p)
newest : ∀ {c r A} → Form c r A
  → Has (B.extend c r A) (Raw.free zero) r (Raw.replace (L.at (weak c)) A)
newest {c} {r} {A} p = type-action {c = B.extend c r A} {d = c} {r = r} {A = A} {σ = weak c} p (weakening {c = c} {r = r} {A = A} p) , B.newest c r A
pair : ∀ {c d r A σ t} → Sub c d σ → Form d r A → Has c t r (Raw.replace (L.at σ) A)
  → Sub c (B.extend d r A) (A.cons t σ)
pair {c} {d} {r} {A} {σ} {t} h p q = fst h , p , B.pair {c = c} {d = d} {r = r} {A = A} {σ = L.at σ} {t = t} (snd (snd h)) (snd q)

application : ∀ {c a b A C f x} → Form c a A → Form (B.extend c a A) b C
  → Has c f (max (suc a) b) (Raw.product A C) → Has c x a A
  → Has c (Raw.application f x) b (Raw.replace (L.at (singleton c x)) C)
application {c} {a} {b} {A} {C} {f} {x} p q hf hx =
  type-action {c = c} {d = B.extend c a A} {r = b} {A = C} {σ = singleton c x} q
    (fst p , p , B.pair {c = c} {d = c} {r = a} {A = A} {σ = L.at (id c)} {t = x}
      (B.identity c) (λ Γ ν v → subst (E.Typing Γ (Raw.read ν x)) (sym (B.identity-value c A Γ ν v)) (snd hx Γ ν v))) ,
  B.application-finite {c = c} {A = A} {B = C} {f = f} {x = x} (snd hf) (snd hx)

convert : ∀ {c t a A b C} → Has c t a A → TypeEq c a A b C → Has c t b C
convert {c} {t} {a} {A} {b} {C} p q = fst (snd q) ,
  B.conversion {c = c} {r = b} {t = t} {A = A} {B = C} (snd p) (snd (fst (snd q))) (snd (snd q))
form-context : ∀ {c d r A} → B.ContextEq c d → Form c r A → Form d r A
form-context {c} {d} {r} {A} e p = B.ContextEq.right e , B.sorted-context {c = c} {d = d} {r = r} {A = A} e (snd p)
term-context : ∀ {c d t r A} → B.ContextEq c d → Has c t r A → Has d t r A
term-context {c} {d} {t} {r} {A} e p = form-context {c = c} {d = d} {r = r} {A = A} e (fst p) ,
  B.typed-context {c = c} {d = d} {t = t} {A = A} e (snd p)
sub-context : ∀ {c c′ d d′ σ} → B.ContextEq c c′ → B.ContextEq d d′ → Sub c d σ → Sub c′ d′ σ
sub-context {c} {c′} {d} {d′} {σ} e f h = B.ContextEq.right e , B.ContextEq.right f ,
  B.sub-context {c = c} {c′ = c′} {d = d} {d′ = d′} {σ = L.at σ} e f (snd (snd h))
