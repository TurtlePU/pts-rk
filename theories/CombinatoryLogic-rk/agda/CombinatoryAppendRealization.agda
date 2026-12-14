{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryAppendRealization where

open import PTSPrelude
import StrongCombinatory as C
import CatalogueStages as St
import AnnotatedCombinatorySource as A
import CombinatoryPrefixReannotation as P
import CombinatoryHeadTyping as H
import CombinatoryRealizedSpine as R
import CombinatoryAppendPackage as AP
import CombinatoryAppendSpine as Append
import CombinatoryTupleSplit as Split
import CombinatoryTupleAppend as Tuple
open C.Catalogue using (Telescope; end; TupleSpine; runTuple)

append-realized : ∀ {n k a b} {rs : St.Ranks k}
  (Ω : A.CatalogueSource.Context n) (h : P.Head) (xs : P.Arguments n)
  (T : Telescope C.empty rs) (D : C.Ty (end T) a) (E : C.Ty (C.ext (end T) D) b)
  (σ : C.Sub (A.CatalogueSource.world Ω) (end (Tuple.appendTel T D)))
  (ds : TupleSpine T (Split.before T D σ) (C.subTm (H.subject h) C.eps))
  (d : C.Ap (runTuple T (Split.before T D σ) (C.subTm (H.subject h) C.eps) ds) (Split.last T D σ))
  → A.CatalogueSource.Realizes Ω (P.annotated h xs) (C.runAp d)
  → C.apTy d ≡ (b , C.subTy (AP.tail T D E) σ)
  → R.Realization Ω h xs (AP.appended T D E) σ
append-realized Ω h xs T D E σ ds d rd pd = R.assemble Ω h xs (AP.appended T D E) σ
  (C.runAp d) rd pd (Append.append T D σ (C.subTm (H.subject h) C.eps) ds d)
