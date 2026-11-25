{-# OPTIONS --cubical --safe --guardedness #-}
module NativeCombinatoryDataEncoding where

-- Full numeric/fixed-catalogue/scoped-code Church quotations. Formation and
-- quotation use only the original six native rules at explicit ranks.
open import PTSPrelude
import CombinatoryDataTree as Data
import CatalogueBasis as Basis
import CatalogueStages as Stages
import CombinatoryAnnotatedCode as A
import CombinatoryLiteralPatterns as P
import NativeChurchTree as Tree
import NativeTyping as N
private module T = A.Syntax A.CatalogueAtom
private variable n m : Nat

number : Nat → Nat → N.Term n
number r i = Tree.encode r (Data.number i)
atom : Nat → A.CatalogueAtom → N.Term n
atom r h = Tree.encode r (Data.atom h)
literal : Nat → P.Code m → N.Term n
literal r t = Tree.encode r (Data.literal t)
annotated : Nat → T.Code m → N.Term n
annotated r t = Tree.encode r (Data.annotated t)

number-typed : (Γ : N.Context n) (r i : Nat) → N.Typ Γ (number r i) (Tree.code-type r)
number-typed Γ r i = Tree.encode-typed Γ r (Data.number i)
atom-typed : (Γ : N.Context n) (r : Nat) (h : A.CatalogueAtom) → N.Typ Γ (atom r h) (Tree.code-type r)
atom-typed Γ r h = Tree.encode-typed Γ r (Data.atom h)
literal-typed : (Γ : N.Context n) (r : Nat) (t : P.Code m) → N.Typ Γ (literal r t) (Tree.code-type r)
literal-typed Γ r t = Tree.encode-typed Γ r (Data.literal t)
annotated-typed : (Γ : N.Context n) (r : Nat) (t : T.Code m) → N.Typ Γ (annotated r t) (Tree.code-type r)
annotated-typed Γ r t = Tree.encode-typed Γ r (Data.annotated t)
