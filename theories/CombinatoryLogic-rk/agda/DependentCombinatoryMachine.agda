{-# OPTIONS --cubical --safe --guardedness #-}
module DependentCombinatoryMachine where

-- A scoped binder-free reduction kernel for the dependent S/K/P families.
-- All rank parameters remain explicit. This is not yet strong readback,
-- a normal-form carrier, or a normalization/adequacy theorem.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import BoundedReduction as Raw
import NativeTyping as Native
import NativePreservation as Preservation
import NativeCombinators as Atom
open import Cubical.Data.Maybe using (Maybe; just; nothing)
open import Cubical.Data.List using (List; []; _∷_)

private
  variable
    n m : Nat

infixl 30 _·_
data Code (n : Nat) : Set where
  K P : (a b : Nat) → Code n
  S : (a b c : Nat) → Code n
  U : Nat → Code n
  var : Fin n → Code n
  _·_ : Code n → Code n → Code n

-- Native binders occur only in this interpretation, not in the machine.
expand : Code n → Native.Term n
expand (K a b) = Atom.K a b
expand (S a b c) = Atom.S a b c
expand (P a b) = Atom.P a b
expand (U i) = Raw.U i
expand (var x) = Raw.var x
expand (f · x) = Raw.app (expand f) (expand x)

rename : (Fin m → Fin n) → Code m → Code n
rename ρ (K a b) = K a b
rename ρ (S a b c) = S a b c
rename ρ (P a b) = P a b
rename ρ (U i) = U i
rename ρ (var x) = var (ρ x)
rename ρ (f · x) = rename ρ f · rename ρ x

expand-rename : (ρ : Fin m → Fin n) (t : Code m)
  → expand (rename ρ t) ≡ Raw.rename ρ (expand t)
expand-rename ρ (K a b) = refl
expand-rename ρ (S a b c) = refl
expand-rename ρ (P a b) = refl
expand-rename ρ (U i) = refl
expand-rename ρ (var x) = refl
expand-rename ρ (f · x) = cong₂ Raw.app (expand-rename ρ f) (expand-rename ρ x)

-- The family body exposed by a saturated P head remains binder-free.
open-family : Code n → Code (suc n)
open-family B = rename fsuc B · var fzero

product-sound : (a b : Nat) (A B : Code n)
  → Raw.Steps (expand (P a b · A · B))
      (Raw.pi (expand A) (expand (open-family B)))
product-sound a b A B = subst
  (Raw.Steps (expand (P a b · A · B)))
  (cong (Raw.pi (expand A)) (cong (λ f → Raw.app f (Raw.var fzero))
    (sym (expand-rename fsuc B))))
  (Atom.P-beta a b (expand A) (expand B))

data _↝_ : Code n → Code n → Set where
  beta-K : (a b : Nat) (A B x y : Code n) → K a b · A · B · x · y ↝ x
  beta-S : (a b c : Nat) (A B C f g x : Code n)
    → S a b c · A · B · C · f · g · x ↝ f · x · (g · x)
  left : {f g x : Code n} → f ↝ g → f · x ↝ g · x
  right : {f x y : Code n} → x ↝ y → f · x ↝ f · y

sound : {t u : Code n} → t ↝ u → Raw.Steps (expand t) (expand u)
sound (beta-K a b A B x y) = Atom.K-beta a b (expand A) (expand B) (expand x) (expand y)
sound (beta-S a b c A B C f g x) = Atom.S-beta a b c
  (expand A) (expand B) (expand C) (expand f) (expand g) (expand x)
sound (left p) = Raw.steps-app (sound p) Raw.done
sound (right p) = Raw.steps-app Raw.done (sound p)

preserves : {Γ : Native.Context n} {T : Native.Term n} {t u : Code n}
  → Native.WellFormed Γ → Native.Typ Γ (expand t) T → t ↝ u
  → Native.Typ Γ (expand u) T
preserves wf p step = Preservation.subject-reductions wf p (sound step)

-- One deterministic weak step. Successful output includes its independently
-- defined reduction certificate; failure does not claim native normality.
step : (t : Code n) → Maybe (Σ (Code n) (λ u → t ↝ u))
step (K a b · A · B · x · y) = just (x , beta-K a b A B x y)
step (S a b c · A · B · C · f · g · x) =
  just ((f · x · (g · x)) , beta-S a b c A B C f g x)
step (f · x) with step f
... | just (g , p) = just (g · x , left p)
... | nothing with step x
... | just (y , p) = just (f · y , right p)
... | nothing = nothing
step (K a b) = nothing
step (S a b c) = nothing
step (P a b) = nothing
step (U i) = nothing
step (var x) = nothing

-- Head observations retain the original spine and every type-family argument.
data Head : Set where
  k p : Nat → Nat → Head
  s : Nat → Nat → Nat → Head
  universe : Nat → Head

data Spine (n : Nat) : Set where
  named : Head → List (Code n) → Spine n
  neutral : Fin n → List (Code n) → Spine n

unspine : Code n → List (Code n) → Spine n
unspine (f · x) args = unspine f (x ∷ args)
unspine (K a b) args = named (k a b) args
unspine (S a b c) args = named (s a b c) args
unspine (P a b) args = named (p a b) args
unspine (U i) args = named (universe i) args
unspine (var x) args = neutral x args

head-code : Head → Code n
head-code (k a b) = K a b
head-code (s a b c) = S a b c
head-code (p a b) = P a b
head-code (universe i) = U i

apply-args : Code n → List (Code n) → Code n
apply-args t [] = t
apply-args t (x ∷ xs) = apply-args (t · x) xs

rebuild : Spine n → Code n
rebuild (named h args) = apply-args (head-code h) args
rebuild (neutral x args) = apply-args (var x) args

rebuild-unspine : (t : Code n) (args : List (Code n))
  → rebuild (unspine t args) ≡ apply-args t args
rebuild-unspine (K a b) args = refl
rebuild-unspine (S a b c) args = refl
rebuild-unspine (P a b) args = refl
rebuild-unspine (U i) args = refl
rebuild-unspine (var x) args = refl
rebuild-unspine (f · x) args = rebuild-unspine f (x ∷ args)

-- Only actual unsaturated combinator heads are function closures. Neutral
-- function values stay neutral; opening them would introduce function eta.
data Kind : Set where
  function product neutral reducible invalid : Kind

pending : Nat → List (Code n) → Kind
pending zero args = reducible
pending (suc d) [] = function
pending (suc d) (_ ∷ args) = pending d args

classify : Spine n → Kind
classify (neutral x args) = neutral
classify (named (k a b) args) = pending 4 args
classify (named (s a b c) args) = pending 6 args
classify (named (p a b) []) = function
classify (named (p a b) (_ ∷ [])) = function
classify (named (p a b) (_ ∷ _ ∷ [])) = product
classify (named (p a b) (_ ∷ _ ∷ _ ∷ args)) = invalid
classify (named (universe i) []) = neutral
classify (named (universe i) (_ ∷ args)) = invalid

-- Regression assertions are scoped and retain dependent rank/type payloads.
k-computes : (a b : Nat) (A B x y : Code n)
  → step (K a b · A · B · x · y) ≡ just (x , beta-K a b A B x y)
k-computes a b A B x y = refl

s-computes : (a b c : Nat) (A B C f g x : Code n)
  → step (S a b c · A · B · C · f · g · x)
    ≡ just ((f · x · (g · x)) , beta-S a b c A B C f g x)
s-computes a b c A B C f g x = refl

p-family-computes : (i : Fin n) → open-family (var i) ≡ var (fsuc i) · var fzero
p-family-computes i = refl

spine-computes : (a b c : Nat) (A B C f g x : Code n)
  → unspine (S a b c · A · B · C · f · g · x) []
    ≡ named (s a b c) (A ∷ B ∷ C ∷ f ∷ g ∷ x ∷ [])
spine-computes a b c A B C f g x = refl

neutral-stays-neutral : (x : Fin n) (args : List (Code n))
  → classify (neutral x args) ≡ neutral
neutral-stays-neutral x args = refl

product-head-computes : (a b : Nat) (A B : Code n)
  → classify (unspine (P a b · A · B) []) ≡ product
product-head-computes a b A B = refl

partial-s-is-function : (a b c : Nat) (A B C f g : Code n)
  → classify (unspine (S a b c · A · B · C · f · g) []) ≡ function
partial-s-is-function a b c A B C f g = refl

k-example : Code zero
k-example = K 0 0 · U 0 · U 0 · U 7 · U 9

k-example-typed : Native.Typ Native.empty (expand k-example) (Raw.U 0)
k-example-typed = Native.application
  (Native.application (Native.application
    (Native.application (Atom.K-typed Native.empty 0 0) (Native.universe 0))
    (Native.universe 0)) (Native.universe 7)) (Native.universe 9)

k-result-typed : Native.Typ Native.empty (expand (U 7)) (Raw.U 0)
k-result-typed = preserves Native.wf-empty k-example-typed
  (beta-K 0 0 (U 0) (U 0) (U 7) (U 9))
