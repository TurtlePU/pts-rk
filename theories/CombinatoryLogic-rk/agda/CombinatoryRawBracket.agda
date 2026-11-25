{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRawBracket where

-- A total single-variable bracket compiler on enriched finite source trees.
-- It returns the shared binder-free runtime and its literal image witness.
-- Typing of the generated program and recursive OUTPUT reannotation are
-- separate obligations; image soundness alone does not establish either.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CombinatoryAnnotatedCode as A
import DependentBracketImages as I
import DependentCombinatoryMachine as M
import NativeAlgebra as N
import BoundedReduction as R
open I using (_·_)
open A.Syntax A.CatalogueAtom using (Code)

private
  variable n : Nat

atom-code : A.CatalogueAtom → I.Code n
atom-code (A.classifier h) = I.classifier-atom h
atom-code (A.stage s) = I.stage-atom s
atom-code (A.base (A.K a b)) = I.atom (M.k a b)
atom-code (A.base (A.P a b)) = I.atom (M.p a b)
atom-code (A.base (A.S a b c)) = I.atom (M.s a b c)
atom-code (A.I1 a) = I.identity-atom a
atom-code (A.I6 a b) = I.i6 a b
atom-code (A.I7 a b) = I.i7 a b
atom-code (A.P3 a b c) = I.p3 a b c

erase : Code n → I.Code n
erase (A.Syntax.universe i) = I.atom (M.universe i)
erase (A.Syntax.atom h) = atom-code h
erase (A.Syntax.var x) = I.var x
erase (A.Syntax.application a b A B f x) = erase f · erase x

private
  atom-weaken : (h : A.CatalogueAtom) → I.rename fsuc (atom-code {n} h) ≡ atom-code h
  atom-weaken (A.classifier h) = refl
  atom-weaken (A.stage s) = refl
  atom-weaken (A.base (A.K a b)) = refl
  atom-weaken (A.base (A.P a b)) = refl
  atom-weaken (A.base (A.S a b c)) = refl
  atom-weaken (A.I1 a) = refl
  atom-weaken (A.I6 a b) = refl
  atom-weaken (A.I7 a b) = refl
  atom-weaken (A.P3 a b c) = refl

  closed-code : Code zero → I.Code n
  closed-code t = I.rename (λ ()) (erase t)

-- Fixed atom classifier programs are DATA, not assumptions about bracket
-- output. A typed caller must supply the source certificates below. The
-- raw algorithm and its forward beta proof work for any such finite data.
ClassifierPrograms : Set
ClassifierPrograms = A.CatalogueAtom → Code zero

Context : Nat → Set
Context n = Fin n → Σ Nat (λ _ → Code n)

compile : ClassifierPrograms → (Γ : Context n) (a : Nat) (A : I.Code n)
  → Code (suc n) → I.Code n
compile cls Γ a A (A.Syntax.universe i) =
  I.atom (M.k zero a) · I.atom (M.universe zero) · A · I.atom (M.universe i)
compile cls Γ a A (A.Syntax.atom h) =
  I.atom (M.k (A.catalogue-rank h) a) · closed-code (cls h) · A · atom-code h
compile cls Γ a A (A.Syntax.var i) = R.caseFin i (I.identity-atom a · A)
  (λ j → I.atom (M.k (fst (Γ j)) a) · erase (snd (Γ j)) · A · I.var j)
compile cls Γ a A (A.Syntax.application b c D E f x) =
  I.atom (M.s a b c) · A · compile cls Γ a A D · compile cls Γ a A E
    · compile cls Γ a A f · compile cls Γ a A x

compiles-to-image : (cls : ClassifierPrograms) (Γ : Context n) (a : Nat)
  (A : I.Code n) (t : Code (suc n)) → I.Image A (compile cls Γ a A t) (erase t)
compiles-to-image cls Γ a A (A.Syntax.universe i) =
  I.constant zero a (I.atom (M.universe zero)) (I.atom (M.universe i))
compiles-to-image cls Γ a A (A.Syntax.atom h) =
  subst (I.Image A (compile cls Γ a A (A.Syntax.atom h))) (atom-weaken h)
    (I.constant (A.catalogue-rank h) a (closed-code (cls h)) (atom-code h))
compiles-to-image cls Γ a A (A.Syntax.var i) = N.fin-cases
  (λ i → I.Image A (compile cls Γ a A (A.Syntax.var i)) (I.var i)) i
  (I.identity a)
  (λ j → I.constant (fst (Γ j)) a (erase (snd (Γ j))) (I.var j))
compiles-to-image cls Γ a A (A.Syntax.application b c D E f x) =
  I.application a b c (compile cls Γ a A D) (compile cls Γ a A E)
    (compiles-to-image cls Γ a A f) (compiles-to-image cls Γ a A x)

reabstract : (cls : ClassifierPrograms) (Γ : Context n) (a : Nat)
  (A : I.Code n) (t : Code (suc n)) → Σ (I.Code n) (λ f → I.Image A f (erase t))
reabstract cls Γ a A t = compile cls Γ a A t , compiles-to-image cls Γ a A t

compile-sound : (cls : ClassifierPrograms) (Γ : Context n) (a : Nat)
  (A : I.Code n) (t : Code (suc n))
  → R.Steps (I.expand (compile cls Γ a A t)) (R.lam (I.expand A) (I.expand (erase t)))
compile-sound cls Γ a A t = I.image-sound (compiles-to-image cls Γ a A t)
