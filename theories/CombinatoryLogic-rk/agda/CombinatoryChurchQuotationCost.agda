{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryChurchQuotationCost where

-- End-to-end construction of the concrete FIXED-TYPE native Church input.
-- No source normalization or proof object is part of its computational data.
open import PTSPrelude
open import Cubical.Data.Nat using (_+_; _·_)
open import Cubical.Data.Nat.Order
open import BinderFreeCore using (Ty)
import SKSource as L
import SKSourceEquality as View
import CombinatoryChurchEncoding as C
import CombinatoryChurchEncodingSound as Sound
import CombinatoryChurchSurface as Surface
import CombinatoryChurchConstructionCost as Compile
import CombinatoryChurchPayload as PayloadBound
import CombinatoryCodePayload as Payload
import CombinatoryDataTree as Data
import CombinatoryDataTreeCost as DataCost
import NativeChurchTree as Tree
import NativeChurchTreeBound as TreeBound
import NativeCombinatoryDataEncoding as Quote
import NativeTyping as N
import BoundedReduction as Raw
import FiniteBounds as Bound

encode : Nat → View.View zero → N.Term zero
encode r t = Quote.annotated r (Surface.close t)

encode-typed : (r : Nat) (t : View.View zero) → N.Typ N.empty (encode r t) (Tree.code-type r)
encode-typed r t = Quote.annotated-typed N.empty r (Surface.close t)

encode-normal : (r : Nat) (t : View.View zero) → Raw.Normal (encode r t)
encode-normal r t = TreeBound.encode-normal r (Data.annotated (Surface.close t))

size-budget : Nat → Nat
size-budget n = 10 + 64 · PayloadBound.bound n

encode-size : (r : Nat) {D : Ty} {t : L.Source L.ε D} → C.Pure t
  → Raw.nodes (encode r (View.forget t)) ≤ size-budget (Raw.nodes (Sound.erase t))
encode-size r {t = t} pure = subst (_≤ size-budget (Raw.nodes (Sound.erase t)))
  (sym (TreeBound.encode-nodes r (Data.annotated (Surface.close (View.forget t)))))
  (≤-k+ {k = 10} (≤-trans (DataCost.annotated-bound (Surface.close (View.forget t)))
    (Bound.product-monotone {a = 64} {b = 64} ≤-refl (PayloadBound.output-size pure))))

-- Quotation walks the binary tree once and allocates exactly the native nodes.
-- The fixed outer universe label is additionally charged in unary units.
quote-work : Nat → Data.Tree → Nat
quote-work r t = suc r + (DataCost.nodes t + Raw.nodes (Tree.encode {zero} r t))

construction-work : Nat → View.View zero → Nat
construction-work r t = 1 + (Compile.close-work t +
  (DataCost.construction-work (Surface.close t) + quote-work r (Data.annotated (Surface.close t))))

construction-budget : Nat → Nat → Nat
construction-budget r n = 1 + (Compile.construction-budget n +
  (65 · PayloadBound.bound n + (suc r + (64 · PayloadBound.bound n + size-budget n))))

construction-bound : (r : Nat) {D : Ty} {t : L.Source L.ε D} → C.Pure t
  → construction-work r (View.forget t) ≤ construction-budget r (Raw.nodes (Sound.erase t))
construction-bound r {t = t} pure = suc-≤-suc (≤-+-≤ (Compile.source-construction-cost t pure)
  (≤-+-≤ (≤-trans (DataCost.construction-bound code)
    (Bound.product-monotone {a = 65} {b = 65} ≤-refl payload))
    (≤-k+ {k = suc r} (≤-+-≤
      (≤-trans (≤-trans (DataCost.nodes-weight (Data.annotated code)) (DataCost.annotated-bound code))
        (Bound.product-monotone {a = 64} {b = 64} ≤-refl payload)) (encode-size r pure)))))
  where
  code = Surface.close (View.forget t)
  payload = PayloadBound.output-size pure
