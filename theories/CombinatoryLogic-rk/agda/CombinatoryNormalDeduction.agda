{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalDeduction where

-- Independent generated normal deduction. All indices are binder-free code;
-- application and instantiation name the actual direct hereditary outputs.
-- No native typing, equality, reduction or successful checker premise occurs.
open import PTSPrelude
open import FiniteSyntax using (Fin; fsuc)
open import Cubical.Data.Maybe using (just)
open import CombinatoryNormalContextData
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
import CombinatoryCanonicalOperations as Pure
import CombinatoryHereditary as H
private module T = A.Syntax A.CatalogueAtom
private variable n a b r s : Nat
private variable Γ : Telescope n
private variable D A B t u f x : T.Code n

mutual
  data Good : Telescope n → Set where
    empty : Good empty
    extend : Good Γ → Form Γ r D → Good (extend Γ r D)

  data Form : (Γ : Telescope n) → Nat → T.Code n → Set where
    universe : (i : Nat) → Form Γ zero (T.universe i)
    decode : Has Γ zero (T.universe r) t → Form Γ r t
    classifier : Has Γ r A t → Form Γ r A
    product : {D : T.Code n} {B : T.Code (suc n)}
      → Form Γ a D → Form (extend Γ a D) b B
      → Form Γ (max (suc a) b) (Atom.product (declarations Γ) a b D B)
    instantiate : {D : T.Code n} {B : T.Code (suc n)}
      → Form Γ a D → Form (extend Γ a D) b B → Has Γ a D x
      → Form Γ b (Pure.instantiate (declarations Γ) a B x)
    weaken : Form Γ a D → Form Γ r A → Form (extend Γ a D) r (T.rename fsuc A)
    domain : {D : T.Code n} {B : T.Code (suc n)}
      → Form Γ r A → H.product-view A ≡ just (H.product a b D B) → Form Γ a D
    family : {D : T.Code n} {B : T.Code (suc n)}
      → Form Γ r A → H.product-view A ≡ just (H.product a b D B) → Form (extend Γ a D) b B

  data Has : (Γ : Telescope n) → Nat → T.Code n → T.Code n → Set where
    code : Form Γ r A → Has Γ zero (T.universe r) A
    lookup : (i : Fin n) → Has Γ (fst (declarations Γ i)) (snd (declarations Γ i)) (T.var i)
    function : {D : T.Code n} {B t : T.Code (suc n)}
      → Form Γ a D → Form (extend Γ a D) b B → Has (extend Γ a D) b B t
      → Has Γ (max (suc a) b) (Atom.product (declarations Γ) a b D B) (C.compile-fixed (declarations Γ) a D t)
    application : {D : T.Code n} {B : T.Code (suc n)}
      → Form Γ a D → Form (extend Γ a D) b B
      → Has Γ (max (suc a) b) (Atom.product (declarations Γ) a b D B) f → Has Γ a D x
      → Has Γ b (Pure.instantiate (declarations Γ) a B x) (Pure.apply (declarations Γ) a b D B f x)
    weaken : Form Γ a D → Has Γ r A t → Has (extend Γ a D) r (T.rename fsuc A) (T.rename fsuc t)
    conversion : Has Γ r A t → Form Γ s B → A ≡ B → Has Γ s B t
