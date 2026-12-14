{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryAnnotatedCode where

-- Computational source data: no QIIRT term, typing proof or native term is
-- part of the recursive grammar, atom rank table or declaration environment.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueBasis as Basis
import CatalogueStages as Stages

module Syntax (Atom : Set) where
  data Code (n : Nat) : Set where
    universe : Nat → Code n
    atom : Atom → Code n
    var : Fin n → Code n
    application : (a b : Nat) → Code n → Code n → Code n → Code n → Code n

  rename : ∀ {m n} → (Fin m → Fin n) → Code m → Code n
  rename ρ (universe i) = universe i
  rename ρ (atom h) = atom h
  rename ρ (var x) = var (ρ x)
  rename ρ (application a b A B f x) =
    application a b (rename ρ A) (rename ρ B) (rename ρ f) (rename ρ x)

  -- This fold traverses each original annotation child, not an inferred
  -- type or newly synthesized family. It is accepted by structural recursion.
  fold : ∀ {n ℓ} {X : Set ℓ}
    → (Nat → X) → (Atom → X) → (Fin n → X)
    → (Nat → Nat → X → X → X → X → X) → Code n → X
  fold u h v app (universe i) = u i
  fold u h v app (atom a) = h a
  fold u h v app (var x) = v x
  fold u h v app (application a b A B f x) =
    app a b (fold u h v app A) (fold u h v app B)
      (fold u h v app f) (fold u h v app x)

data SKP : Set where
  K P : Nat → Nat → SKP
  S : Nat → Nat → Nat → SKP

data CatalogueAtom : Set where
  base : SKP → CatalogueAtom
  classifier : Basis.Atom → CatalogueAtom
  stage : Stages.Scheme → CatalogueAtom
  I1 : Nat → CatalogueAtom
  I6 I7 : Nat → Nat → CatalogueAtom
  P3 : Nat → Nat → Nat → CatalogueAtom

catalogue-rank : CatalogueAtom → Nat
catalogue-rank (base (K a b)) = Basis.rank (Basis.K a b)
catalogue-rank (base (P a b)) = Basis.rank (Basis.P a b)
catalogue-rank (base (S a b c)) = Basis.rank (Basis.S a b c)
catalogue-rank (classifier h) = zero
catalogue-rank (stage s) = Stages.type-rank s
catalogue-rank (I1 a) = Basis.rank (Basis.I1 a)
catalogue-rank (I6 a b) = Basis.rank (Basis.I6 a b)
catalogue-rank (I7 a b) = Basis.rank (Basis.I7 a b)
catalogue-rank (P3 a b c) = Basis.rank (Basis.P3 a b c)


-- Fixed classifier data, shared by both annotated and erased compilers.
classifier-program : CatalogueAtom → Syntax.Code CatalogueAtom zero
classifier-program (base (K a b)) = Syntax.atom (classifier (Basis.K a b))
classifier-program (base (P a b)) = Syntax.atom (classifier (Basis.P a b))
classifier-program (base (S a b c)) = Syntax.atom (classifier (Basis.S a b c))
classifier-program (I1 a) = Syntax.atom (classifier (Basis.I1 a))
classifier-program (I6 a b) = Syntax.atom (classifier (Basis.I6 a b))
classifier-program (I7 a b) = Syntax.atom (classifier (Basis.I7 a b))
classifier-program (P3 a b c) = Syntax.atom (classifier (Basis.P3 a b c))
classifier-program (classifier h) = Syntax.universe (Basis.rank h)
classifier-program (stage s) = Syntax.atom (stage (Stages.classifier-code s))
