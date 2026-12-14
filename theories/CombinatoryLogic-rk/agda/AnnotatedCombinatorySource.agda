{-# OPTIONS --cubical --safe --guardedness #-}
module AnnotatedCombinatorySource where

-- An enriched binder-free syntax. Application carries domain and family
-- CODE CHILDREN, so bracket abstraction can recurse on their actual trees.
-- Its source interpretation uses only the established QIIRT's typing paths;
-- no native equality, native typing or native normalization is a premise.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import BoundedReduction using (caseFin)
open import CombinatoryAnnotatedCode public
import StrongCombinatory as C
import CatalogueBasis as Basis
import CombinatoryClassifiers as Classifiers
open import CombinatoryLogical using (productFamily)

-- A fixed family of closed source atoms is a parameter of the signature,
-- not an admission rule taking an arbitrary native term or theorem.
module Source (Atom : Set) (closed : Atom → C.Tm C.empty) where
  open Syntax Atom public

  data Context : Nat → Set
  world : ∀ {n} → Context n → C.Con
  environment : ∀ {n} (Γ : Context n) → Fin n → C.Tm (world Γ)
  data Realizes {n : Nat} (Γ : Context n) : Code n → C.Tm (world Γ) → Set

  data Context where
    empty : Context zero
    extend : ∀ {n} (Γ : Context n) (r : Nat) (A : Code n)
      (t : C.Tm (world Γ)) → Realizes Γ A t
      → C.tyOf t ≡ (zero , C.U r) → Context (suc n)

  world empty = C.empty
  world (extend Γ r A t d p) = C.ext (world Γ) (C.El r t p)

  environment empty ()
  environment (extend Γ r A t d p) i = caseFin i (C.q (C.El r t p))
    (λ x → C.subTm (environment Γ x) (C.wk (C.El r t p)))

  data Realizes Γ where
    universe-code : (i : Nat) → Realizes Γ (universe i) (C.univ i)
    atom-code : (h : Atom) → Realizes Γ (atom h) (C.subTm (closed h) C.eps)
    variable-code : (x : Fin _) → Realizes Γ (var x) (environment Γ x)
    application-code : (a b : Nat) {A B f x : Code _}
      {A′ B′ f′ x′ : C.Tm (world Γ)}
      → Realizes Γ A A′ → Realizes Γ B B′
      → Realizes Γ f f′ → Realizes Γ x x′
      → (pA : C.tyOf A′ ≡ (zero , C.U a))
      → (pB : C.tyOf B′ ≡ (suc a , C.Pi (C.El a A′ pA) (C.U b)))
      → (pf : C.tyOf f′ ≡ (max (suc a) b ,
          C.Pi (C.El a A′ pA) (productFamily a b (A′ , pA) (B′ , pB))))
      → (px : C.tyOf x′ ≡ (a , C.El a A′ pA))
      → Realizes Γ (application a b A B f x)
          (C.runAp (C.makeAp {f = f′} {x = x′} (C.El a A′ pA)
            (productFamily a b (A′ , pA) (B′ , pB)) pf px))

  -- Normalize the empty substitution once at the generic source interface.
  closed-atom : (h : Atom) → Realizes empty (atom h) (closed h)
  closed-atom h = subst (Realizes empty (atom h))
    (cong (C.subTm (closed h)) (sym (C.eta-empty (C.id {Γ = C.empty})))
      ∙ C.tm-id (closed h)) (atom-code h)

  -- Context declarations retain the exact finite source code used to
  -- classify each variable. No arbitrary source Ty is silently quoted.
  declaration : ∀ {n} (Γ : Context n) → Fin n → Σ Nat (λ _ → Code n)
  declaration empty ()
  declaration (extend Γ r A t d p) i = caseFin i (r , rename fsuc A)
    (λ x → fst (declaration Γ x) , rename fsuc (snd (declaration Γ x)))

-- The current SKP source is an actual instance. Extending this finite family
-- with retained catalogue atoms does not change the recursive grammar.
import SCanonical as SC

SKP-closed : SKP → C.Tm C.empty
SKP-closed (K a b) = C.K-atom a b
SKP-closed (P a b) = C.P a b
SKP-closed (S a b c) = SC.S a b c

module SKPSource = Source SKP SKP-closed

-- This instance uses genuine constructors of the extended source QIIRT.
-- Native catalogue proofs alone are not used to manufacture source terms.
catalogue-closed : CatalogueAtom → C.Tm C.empty
catalogue-closed (base h) = SKP-closed h
catalogue-closed (classifier h) = Classifiers.code h
catalogue-closed (stage s) = C.exposure s (Classifiers.canonical (C.Catalogue.head s))
catalogue-closed (I1 a) = C.I1 a
catalogue-closed (I6 a b) = C.I6 a b
catalogue-closed (I7 a b) = C.I7 a b
catalogue-closed (P3 a b c) = C.P3 a b c

module CatalogueSource = Source CatalogueAtom catalogue-closed
