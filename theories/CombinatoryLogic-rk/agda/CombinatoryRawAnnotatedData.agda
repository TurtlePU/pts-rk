{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRawAnnotatedData where

-- The computational code remains binder-free. This is only the total
-- interpretation used in soundness of arbitrary first-order certificate data.
open import PTSPrelude
import CombinatoryDataTree as D
open import CombinatoryRawExpansionData
import CombinatoryRawHeadData as H

pattern f6 a b D F f x = D.node a (D.node b (D.node D (D.node F (D.node f (D.node x D.leaf)))))

annotated : D.Tree → Term
annotated (tag0 (f1 r)) = universe (number r)
annotated (tag1 (f1 h)) = H.head h
annotated (tag2 (f1 i)) = free (number i)
annotated (tag3 (f6 a b D F f x)) = application (annotated f) (annotated x)
annotated _ = universe zero

data Terms : Set where
  nil : Terms
  cons : Term → Terms → Terms

raw-list : D.Tree → Terms
raw-list D.leaf = nil
raw-list (D.node t ts) = cons (decode t) (raw-list ts)

context : D.Tree → Terms
context D.leaf = nil
context (D.node (f2 r D₀) g) = cons (annotated D₀) (context g)
context (D.node _ g) = cons (universe zero) (context g)

images : D.Tree → Terms
images D.leaf = nil
images (D.node t ts) = cons (annotated t) (images ts)
