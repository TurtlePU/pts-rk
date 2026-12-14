{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRawDelayedContexts where

-- Declaration ranks are retained separately from the rank-erased finite
-- expansion certificates. Their values never come from typing evidence.
open import PTSPrelude
import CombinatoryDataTree as D
import CombinatoryRawAnnotatedData as A
import CombinatoryRawDelayedData as Raw
import CombinatoryBoundedContexts as B
open import CombinatoryRawExpansionData
open import CombinatoryRawHeadData using (f3)

old : D.Tree → B.Context
old D.leaf = B.empty
old (D.node (f2 r A₀) Γ) = B.extend (old Γ) (number r) (A.annotated A₀)
old (D.node _ Γ) = B.extend (old Γ) zero (universe zero)
context : D.Tree → B.Context
context (tag0 (f1 Γ)) = old Γ
context (tag1 (f3 Γ r A)) = B.extend (context Γ) (number r) (Raw.type A)
context _ = B.empty

entries-old : (Γ : D.Tree) → B.entries (old Γ) ≡ A.context Γ
entries-old D.leaf = refl
entries-old (D.node (f2 r A₀) Γ) = cong (A.cons (A.annotated A₀)) (entries-old Γ)
entries-old (D.node D.leaf Γ) = cong (A.cons (universe zero)) (entries-old Γ)
entries-old (D.node (D.node x D.leaf) Γ) = cong (A.cons (universe zero)) (entries-old Γ)
entries-old (D.node (D.node x (D.node y (D.node v vs))) Γ) = cong (A.cons (universe zero)) (entries-old Γ)
entries : (Γ : D.Tree) → B.entries (context Γ) ≡ Raw.context Γ
entries D.leaf = refl
entries (D.node D.leaf D.leaf) = refl
entries (D.node D.leaf (D.node Γ D.leaf)) = entries-old Γ
entries (D.node D.leaf (D.node Γ (D.node v vs))) = refl
entries (D.node (D.node D.leaf D.leaf) D.leaf) = refl
entries (D.node (D.node D.leaf D.leaf) (D.node x D.leaf)) = refl
entries (D.node (D.node D.leaf D.leaf) (D.node x (D.node y D.leaf))) = refl
entries (D.node (D.node D.leaf D.leaf) (D.node Γ (D.node r (D.node A D.leaf)))) = cong (A.cons (Raw.type A)) (entries Γ)
entries (D.node (D.node D.leaf D.leaf) (D.node x (D.node y (D.node w (D.node v vs))))) = refl
entries (D.node (D.node D.leaf (D.node x xs)) fs) = refl
entries (D.node (D.node (D.node x xs) ys) fs) = refl
