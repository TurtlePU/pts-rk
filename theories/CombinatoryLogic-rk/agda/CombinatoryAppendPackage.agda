{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryAppendPackage where

open import PTSPrelude
import StrongCombinatory as C
import CatalogueStages as St
open import CombinatoryTypedPackages using (Package; from)
open import CombinatoryTupleAppend using (appendTel)
open C.Catalogue using (Telescope; done; step; end)
private variable Γ : C.Con

tail : ∀ {n a b} {rs : St.Ranks n} (T : Telescope Γ rs)
  (A : C.Ty (end T) a) → C.Ty (C.ext (end T) A) b → C.Ty (end (appendTel T A)) b
tail done A B = B
tail (step D T) A B = tail T A B

appended : ∀ {n a b} {rs : St.Ranks n} (T : Telescope Γ rs)
  (A : C.Ty (end T) a) → C.Ty (C.ext (end T) A) b → Package Γ
appended T A B = from (appendTel T A) (tail T A B)
