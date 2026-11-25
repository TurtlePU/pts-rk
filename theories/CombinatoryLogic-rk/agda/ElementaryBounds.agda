{-# OPTIONS --cubical --safe --guardedness #-}
module ElementaryBounds where

-- Finite expression certificates for elementary numerical bounds. Exponent
-- bases are fixed positive constants; no input-dependent iteration is hidden.
open import PTSPrelude
open import Cubical.Data.Nat using (_+_; _·_; _^_)
open import Cubical.Data.Nat.Order
import FiniteBounds as Bounds

data Expr : Set where
  constant : Nat → Expr
  argument : Expr
  add multiply : Expr → Expr → Expr
  power : Nat → Expr → Expr

eval : Expr → Nat → Nat
eval (constant c) n = c
eval argument n = n
eval (add a b) n = eval a n + eval b n
eval (multiply a b) n = eval a n · eval b n
eval (power b e) n = suc b ^ eval e n

monotone : (e : Expr) {m n : Nat} → m ≤ n → eval e m ≤ eval e n
monotone (constant c) p = ≤-refl
monotone argument p = p
monotone (add a b) p = ≤-+-≤ (monotone a p) (monotone b p)
monotone (multiply a b) p = Bounds.product-monotone (monotone a p) (monotone b p)
monotone (power b e) p = Bounds.power-exponent-monotone (suc b) (suc-≤-suc zero-≤) (monotone e p)

compose : Expr → Expr → Expr
compose (constant c) e = constant c
compose argument e = e
compose (add a b) e = add (compose a e) (compose b e)
compose (multiply a b) e = multiply (compose a e) (compose b e)
compose (power b a) e = power b (compose a e)

compose-eval : (e f : Expr) (n : Nat) → eval (compose e f) n ≡ eval e (eval f n)
compose-eval (constant c) f n = refl
compose-eval argument f n = refl
compose-eval (add a b) f n = cong₂ _+_ (compose-eval a f n) (compose-eval b f n)
compose-eval (multiply a b) f n = cong₂ _·_ (compose-eval a f n) (compose-eval b f n)
compose-eval (power b a) f n = cong (suc b ^_) (compose-eval a f n)

tower : Nat → Expr → Expr
tower zero e = e
tower (suc d) e = power 1 (tower d e)
tower-eval : (d : Nat) (e : Expr) (n : Nat) → eval (tower d e) n ≡ Bounds.tower d (eval e n)
tower-eval zero e n = refl
tower-eval (suc d) e n = cong (2 ^_) (tower-eval d e n)

record Function : Set where
  constructor certified
  field
    value : Nat → Nat
    expression : Expr
    agrees : (n : Nat) → eval expression n ≡ value n
open Function public

literal : Nat → Function
literal c = certified (λ _ → c) (constant c) (λ _ → refl)
input : Function
input = certified (λ n → n) argument (λ _ → refl)
infixl 6 _⊕_
infixl 7 _⊗_
_⊕_ _⊗_ : Function → Function → Function
f ⊕ g = certified (λ n → value f n + value g n) (add (expression f) (expression g))
  (λ n → cong₂ _+_ (agrees f n) (agrees g n))
f ⊗ g = certified (λ n → value f n · value g n) (multiply (expression f) (expression g))
  (λ n → cong₂ _·_ (agrees f n) (agrees g n))
exponential : Nat → Function → Function
exponential b f = certified (λ n → suc b ^ value f n) (power b (expression f))
  (λ n → cong (suc b ^_) (agrees f n))
change : (f : Function) (g : Nat → Nat) → ((n : Nat) → value f n ≡ g n) → Function
change f g p = certified g (expression f) (λ n → agrees f n ∙ p n)

Elementary : (Nat → Nat) → Set
Elementary f = Σ Expr (λ e → (n : Nat) → eval e n ≡ f n)
certificate : (f : Function) → Elementary (value f)
certificate f = expression f , agrees f

bound-monotone : {f : Nat → Nat} → Elementary f → {m n : Nat} → m ≤ n → f m ≤ f n
bound-monotone (e , p) {m} {n} q = subst (λ k → k ≤ _) (p m)
  (subst (eval e m ≤_) (p n) (monotone e q))
