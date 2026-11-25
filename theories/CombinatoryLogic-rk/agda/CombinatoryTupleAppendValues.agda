{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryTupleAppendValues where

open import PTSPrelude
import StrongCombinatory as C
import CatalogueStages as St
import CombinatoryArgumentRealization as V
import CombinatoryTupleAppend as A
open C.Catalogue using (Telescope; done; step; end; base-sub)

values-extend : ∀ {Γ Δ n a} {rs : St.Ranks n} (T : Telescope Δ rs)
  (D : C.Ty (end T) a) (σ : C.Sub Γ (end T)) (x : C.Tm Γ)
  (px : C.tyOf x ≡ (a , C.subTy D σ))
  → V.values (A.appendTel T D) (A.extend-sub T D σ x px) ≡ V.snoc (V.values T σ) x
values-extend done D σ x px = cong (V.snoc V.empty) (C.beta-snd-derived σ x px)
values-extend (step B T) D σ x px = cong₂ V.prepend
  (cong C.sndS (A.extend-base T D σ x px)) (values-extend T D σ x px)
