{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryLiteralReadback where

-- Finite certificate data for fixed-head reconstruction. Lambda/Pi occur
-- only in the certificate shape, never as combinatory term constructors.
-- No native typing, reduction, equality or normalization is imported.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import CombinatoryLiteralPatterns as P
import CombinatoryAnnotatedCode as A
import CombinatoryDataTree as D
import CatalogueStages as St
private variable n : Nat

data Shape (n : Nat) : Set where
  universe : Nat → Shape n
  variable-term : Fin n → Shape n
  application : Shape n → Shape n → Shape n
  product function : Shape n → Shape (suc n) → Shape n

data Reads {n : Nat} : P.Code n → Shape n → Set where
  universe : (r : Nat) → Reads {n} (P.universe r) (universe r)
  variable-term : (i : Fin n) → Reads (P.var i) (variable-term i)
  application : {f x : P.Code n} {F X : Shape n}
    → Reads f F → Reads x X → Reads (f P.· x) (application F X)
  function : {A f : P.Code n} {b : P.Code (suc n)} {D : Shape n} {B : Shape (suc n)}
    → P.Image A f b → Reads A D → Reads b B → Reads f (function D B)
  product : (a b : Nat) {A f : P.Code n} {t : P.Code (suc n)} {D : Shape n} {B : Shape (suc n)}
    → P.Image A f t → Reads A D → Reads t B
    → Reads (P.atom (A.base (A.P a b)) P.· A P.· f) (product D B)

shape : Shape n → D.Tree
shape (universe r) = D.tag 0 (D.field1 (D.number r))
shape (variable-term i) = D.tag 2 (D.field1 (D.number (St.index i)))
shape (application f x) = D.tag 3 (D.field2 (shape f) (shape x))
shape (function A b) = D.tag 4 (D.field2 (shape A) (shape b))
shape (product A B) = D.tag 5 (D.field2 (shape A) (shape B))
