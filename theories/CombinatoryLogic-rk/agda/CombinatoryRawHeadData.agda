{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRawHeadData where

-- A total interpretation of fixed head/telescope fields, reusing the one
-- independently defined literal catalogue. Out-of-range raw stage indices
-- have a fallback; a genuine stage certificate proves the selected result.
open import PTSPrelude
import CatalogueBasis as B
import CatalogueStages as St
import CombinatoryDataTree as D
import CombinatoryLiteralHeads as H
import CombinatoryLiteralReadback as L
open import CombinatoryRawExpansionData
private variable n k r : Nat

pattern f3 x y w = D.node x (D.node y (D.node w D.leaf))
pattern f4 x y w v = D.node x (D.node y (D.node w (D.node v D.leaf)))
pattern tag6 xs = D.node (s (s (s (s (s (s z)))))) xs
pattern tag7 xs = D.node (s (s (s (s (s (s (s z))))))) xs
pattern tag8 xs = D.node (s (s (s (s (s (s (s (s z)))))))) xs

shape : L.Shape n → Term
shape (L.universe r) = universe r
shape (L.variable-term i) = free (St.index i)
shape (L.product A B) = product (shape A) (shape B)
shape (L.function A t) = function (shape A) (shape t)
shape (L.application f x) = application (shape f) (shape x)

data Telescope : Set where
  end : Term → Telescope
  bind : Term → Telescope → Telescope

telescope : {rs : St.Ranks k} → H.Telescope n rs r → Telescope
telescope (H.end A) = end (shape A)
telescope (H.bind A ts) = bind (shape A) (telescope ts)

decode-telescope : D.Tree → Telescope
decode-telescope (tag0 (f1 A)) = end (decode A)
decode-telescope (tag1 (f2 A ts)) = bind (decode A) (decode-telescope ts)
decode-telescope _ = end (universe zero)

term : Telescope → Term
term (end A) = A
term (bind A ts) = product A (term ts)

cut : Telescope → Nat → Nat → Telescope
cut ts zero d = end (universe d)
cut (bind A ts) (suc k) d = bind A (cut ts k d)
cut (end A) (suc k) d = end (universe zero)

domain : Telescope → Nat → Telescope
domain (bind A ts) zero = end A
domain (bind A ts) (suc j) = bind A (domain ts j)
domain (end A) j = end (universe zero)

exposed : Telescope → Nat → Term
exposed ts zero = term ts
exposed (bind A ts) (suc e) = function A (exposed ts e)
exposed (end A) (suc e) = universe zero

basis : D.Tree → B.Atom
basis (tag0 (f2 a b)) = B.K (number a) (number b)
basis (tag1 (f2 a b)) = B.P (number a) (number b)
basis (tag2 (f3 a b c)) = B.S (number a) (number b) (number c)
basis (tag3 (f1 a)) = B.I1 (number a)
basis (tag4 (f2 a b)) = B.I6 (number a) (number b)
basis (tag5 (f2 a b)) = B.I7 (number a) (number b)
basis (tag6 (f3 a b c)) = B.P3 (number a) (number b) (number c)
basis _ = B.I1 zero

fixed : D.Tree → Telescope
fixed h = telescope (H.fixed {n = zero} (basis h))

stage : D.Tree → Term
stage (tag0 (f2 h e)) = exposed (fixed h) (number e)
stage (tag1 (f4 h k e d)) = exposed (cut (fixed h) (number k) (number d)) (number e)
stage (tag2 (f3 h j e)) = exposed (domain (fixed h) (number j)) (number e)
stage _ = universe zero

head : D.Tree → Term
head (tag7 (f1 h)) = term (fixed h)
head (tag8 (f1 code)) = stage code
head h = shape (H.basis-term {n = zero} (basis h))
