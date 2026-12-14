{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryClassifierCertificate where
open import PTSPrelude
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
open A.CatalogueSource using (Code)

record ClassifierCertificate (h : A.CatalogueAtom) (t : Code zero) : Set where
  field
    value : C.Tm C.empty
    realizes : A.CatalogueSource.Realizes A.CatalogueSource.empty t value
    sorted : C.tyOf value ≡ (zero , C.U (A.catalogue-rank h))
    classifies : C.tyOf (A.catalogue-closed h)
      ≡ (A.catalogue-rank h , C.El (A.catalogue-rank h) value sorted)

