{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDataTree where

-- One finite first-order datatype for all rank labels, fixed atom schemas,
-- scoped literal programs and their full four-child annotations. Variable
-- scope is retained by its numeric index; admissibility is a separate proof.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import CatalogueBasis as B
import CatalogueStages as S
import CombinatoryAnnotatedCode as A
import CombinatoryLiteralPatterns as P
private module T = A.Syntax A.CatalogueAtom

data Tree : Set where
  leaf : Tree
  node : Tree → Tree → Tree

number : Nat → Tree
number zero = leaf
number (suc n) = node leaf (number n)

field1 : Tree → Tree
field1 x = node x leaf
field2 : Tree → Tree → Tree
field2 x y = node x (field1 y)
field3 : Tree → Tree → Tree → Tree
field3 x y z = node x (field2 y z)
field4 : Tree → Tree → Tree → Tree → Tree
field4 x y z w = node x (field3 y z w)

tag : Nat → Tree → Tree
tag i fields = node (number i) fields

basis : B.Atom → Tree
basis (B.K a b) = tag 0 (field2 (number a) (number b))
basis (B.P a b) = tag 1 (field2 (number a) (number b))
basis (B.S a b c) = tag 2 (field3 (number a) (number b) (number c))
basis (B.I1 a) = tag 3 (field1 (number a))
basis (B.I6 a b) = tag 4 (field2 (number a) (number b))
basis (B.I7 a b) = tag 5 (field2 (number a) (number b))
basis (B.P3 a b c) = tag 6 (field3 (number a) (number b) (number c))

scheme : S.Scheme → Tree
scheme (S.full h e) = tag 0 (field2 (basis h) (number (S.index e)))
scheme (S.sort-tail h k e d) = tag 1 (field4 (basis h) (number (S.index k)) (number (S.index e)) (number d))
scheme (S.domain-prefix h j e) = tag 2 (field3 (basis h) (number (S.index j)) (number (S.index e)))

atom : A.CatalogueAtom → Tree
atom (A.base (A.K a b)) = tag 0 (field2 (number a) (number b))
atom (A.base (A.P a b)) = tag 1 (field2 (number a) (number b))
atom (A.base (A.S a b c)) = tag 2 (field3 (number a) (number b) (number c))
atom (A.I1 a) = tag 3 (field1 (number a))
atom (A.I6 a b) = tag 4 (field2 (number a) (number b))
atom (A.I7 a b) = tag 5 (field2 (number a) (number b))
atom (A.P3 a b c) = tag 6 (field3 (number a) (number b) (number c))
atom (A.classifier h) = tag 7 (field1 (basis h))
atom (A.stage s) = tag 8 (field1 (scheme s))

literal : ∀ {n} → P.Code n → Tree
literal (P.universe r) = tag 0 (field1 (number r))
literal (P.atom h) = tag 1 (field1 (atom h))
literal (P.var i) = tag 2 (field1 (number (S.index i)))
literal (f P.· x) = tag 3 (field2 (literal f) (literal x))

annotated : ∀ {n} → T.Code n → Tree
annotated (T.universe r) = tag 0 (field1 (number r))
annotated (T.atom h) = tag 1 (field1 (atom h))
annotated (T.var i) = tag 2 (field1 (number (S.index i)))
annotated (T.application a b D E f x) = tag 3
  (node (number a) (node (number b) (field4 (annotated D) (annotated E) (annotated f) (annotated x))))
