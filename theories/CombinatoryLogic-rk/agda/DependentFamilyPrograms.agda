{-# OPTIONS --cubical --safe --guardedness #-}
module DependentFamilyPrograms where

-- Actual finite binder-free programs for the dependent product family.
-- Every template is composed from S/K/P and the retained I6/I7/P3 atoms.
-- The laws below are forward reductions of original annotated native terms;
-- source typing/reannotation is a separate certificate obligation.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import BoundedReduction as Raw
import NativeCombinators as Atom
import NativeCatalogueAtoms as Catalogue
import DependentCombinatoryMachine as Machine
open import DependentBracketImages

private
  variable n : Nat

constant-code : (r a : Nat) → Code n → Code n → Code n → Code n
constant-code r a T A t = atom (Machine.k r a) · T · A · t

product-code : (a b : Nat) → Code n → Code n → Code n
product-code a b A B = atom (Machine.p a b) · A · B

constant-applied : (r a : Nat) (T A t x : Code n)
  → Raw.Steps (expand (constant-code r a T A t · x)) (expand t)
constant-applied r a T A t x = Atom.K-beta r a (expand T) (expand A) (expand t) (expand x)

-- D : U_d, F : Π D.U_e, f : Π y:D.F y, g : Π x:A.D.
-- All three S annotation families are actual recursive source programs.
postcompose : (a d e : Nat) (A D F f g : Code n) → Code n
postcompose a d e A D F f g = atom (Machine.s a d e) · A
  · constant-code zero a (atom (Machine.universe d)) A D
  · constant-code (suc d) a (i6 d e · D) A F
  · constant-code (max (suc d) e) a (product-code d e D F) A f
  · g

postcompose-applied : (a d e : Nat) (A D F f g x : Code n)
  → Raw.Steps (expand (postcompose a d e A D F f g · x)) (expand (f · (g · x)))
postcompose-applied a d e A D F f g x = Raw.steps-trans
  (Atom.S-beta a d e (expand A)
    (expand (constant-code zero a (atom (Machine.universe d)) A D))
    (expand (constant-code (suc d) a (i6 d e · D) A F))
    (expand (constant-code (max (suc d) e) a (product-code d e D F) A f))
    (expand g) (expand x))
  (Raw.steps-app (constant-applied (max (suc d) e) a (product-code d e D F) A f x) Raw.done)

postcompose-constant : (a d e : Nat) (A D E f g : Code n) → Code n
postcompose-constant a d e A D E f g = postcompose a d e A D
  (constant-code zero d (atom (Machine.universe e)) D E) f g

-- x ↦ Π y:B x.U_c, where B : Π x:A.U_b.
sort-product-family : (a b c : Nat) (A B : Code n) → Code n
sort-product-family a b c A B = postcompose-constant a zero zero A
  (atom (Machine.universe b)) (atom (Machine.universe (suc b))) (i6 b c) B

sort-product-applied : (a b c : Nat) (A B x : Code n)
  → Raw.Steps (expand (sort-product-family a b c A B · x))
      (Raw.pi (expand (B · x)) (Raw.U c))
sort-product-applied a b c A B x = Raw.steps-trans
  (postcompose-applied a zero zero A (atom (Machine.universe b))
    (constant-code zero zero (atom (Machine.universe zero))
      (atom (Machine.universe b)) (atom (Machine.universe (suc b)))) (i6 b c) B x)
  (Catalogue.I6-beta b c (expand (B · x)))

-- x ↦ λy:B x.U_c. The lambda is a proof-side interpretation of I7.
sort-lambda-family : (a b c : Nat) (A B : Code n) → Code n
sort-lambda-family a b c A B = postcompose a zero (suc b) A
  (atom (Machine.universe b)) (i6 b zero) (i7 b c) B

sort-lambda-applied : (a b c : Nat) (A B x : Code n)
  → Raw.Steps (expand (sort-lambda-family a b c A B · x))
      (Raw.lam (expand (B · x)) (Raw.U c))
sort-lambda-applied a b c A B x = Raw.steps-trans
  (postcompose-applied a zero (suc b) A
    (atom (Machine.universe b)) (i6 b zero) (i7 b c) B x)
  (Raw.next Raw.beta Raw.done)

-- x ↦ P_bc (B x). P3 supplies the formerly self-dependent classifier.
product-head-family : (a b c : Nat) (A B : Code n) → Code n
product-head-family a b c A B = postcompose a zero (suc (suc b)) A
  (atom (Machine.universe b)) (p3 b c (max (suc b) c)) (atom (Machine.p b c)) B

product-head-applied : (a b c : Nat) (A B x : Code n)
  → Raw.Steps (expand (product-head-family a b c A B · x))
      (expand (atom (Machine.p b c) · (B · x)))
product-head-applied a b c A B x = postcompose-applied a zero (suc (suc b)) A
  (atom (Machine.universe b)) (p3 b c (max (suc b) c)) (atom (Machine.p b c)) B x

-- x ↦ Π y:B x.C x y. Neither a generic lambda node nor an abstraction
-- theorem is hidden in this definition: every operation above is a finite
-- source expression using the same shared runtime.
dependent-product-family : (a b c : Nat) (A B C : Code n) → Code n
dependent-product-family a b c A B C = atom (Machine.s a (suc b) zero) · A · Q
  · sort-lambda-family a (suc b) (max (suc b) c) A Q
  · product-head-family a b c A B · C
  where Q = sort-product-family a b c A B

dependent-product-applied : (a b c : Nat) (A B C x : Code n)
  → Raw.Steps (expand (dependent-product-family a b c A B C · x))
      (Raw.pi (expand (B · x))
        (Raw.app (Raw.shift (expand (C · x))) (Raw.var fzero)))
dependent-product-applied a b c A B C x = Raw.steps-trans
  (Atom.S-beta a (suc b) zero (expand A) (expand Q)
    (expand (sort-lambda-family a (suc b) (max (suc b) c) A Q))
    (expand (product-head-family a b c A B)) (expand C) (expand x))
  (Raw.steps-trans (Raw.steps-app (product-head-applied a b c A B x) Raw.done)
    (Atom.P-beta b c (expand (B · x)) (expand (C · x))))
  where Q = sort-product-family a b c A B

open-family : Code n → Code (suc n)
open-family B = rename fsuc B · var fzero

-- The two S telescope annotations missing from the pure SKP interface are
-- now finite programs over the retained catalogue extension.
S-family-domain : (a b c : Nat) (A B : Code n) → Code n
S-family-domain a b c A B = product-code a (suc b) A (sort-product-family a b c A B)

S-family-domain-sound : (a b c : Nat) (A B : Code n)
  → Raw.Steps (expand (S-family-domain a b c A B))
      (Raw.pi (expand A) (Raw.pi (expand (open-family B)) (Raw.U c)))
S-family-domain-sound a b c A B = Raw.steps-trans
  (Atom.P-beta a (suc b) (expand A) (expand (sort-product-family a b c A B)))
  (Raw.steps-pi Raw.done (subst
    (λ f → Raw.Steps (Raw.app f (Raw.var fzero))
      (Raw.pi (expand (open-family B)) (Raw.U c)))
    (expand-rename fsuc (sort-product-family a b c A B))
    (sort-product-applied a b c (rename fsuc A) (rename fsuc B) (var fzero))))

S-function-domain : (a b c : Nat) (A B C : Code n) → Code n
S-function-domain a b c A B C = product-code a (max (suc b) c) A
  (dependent-product-family a b c A B C)

S-function-domain-sound : (a b c : Nat) (A B C : Code n)
  → Raw.Steps (expand (S-function-domain a b c A B C))
      (Raw.pi (expand A) (Raw.pi (expand (open-family B))
        (Raw.app (Raw.shift (expand (open-family C))) (Raw.var fzero))))
S-function-domain-sound a b c A B C = Raw.steps-trans
  (Atom.P-beta a (max (suc b) c) (expand A) (expand (dependent-product-family a b c A B C)))
  (Raw.steps-pi Raw.done (subst
    (λ f → Raw.Steps (Raw.app f (Raw.var fzero))
      (Raw.pi (expand (open-family B))
        (Raw.app (Raw.shift (expand (open-family C))) (Raw.var fzero))))
    (expand-rename fsuc (dependent-product-family a b c A B C))
    (dependent-product-applied a b c (rename fsuc A) (rename fsuc B) (rename fsuc C) (var fzero))))
