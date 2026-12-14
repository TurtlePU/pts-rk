{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalAllAtoms where

-- Total finite head reconstruction into the full canonical normal algebra.
-- Stage programs share their fixed classifier telescope. All original native
-- and source-equational agreement is proved, not supplied to reconstruction.
open import PTSPrelude
import CombinatoryAnnotatedCode as A
import CombinatoryCanonicalAtoms as Atoms
import CombinatoryNormalAlgebra as N
import CombinatoryNormalValues as V
import CombinatoryNormalCatalogue as C
import CombinatoryNormalCatalogueCertificates as Certified
import CombinatoryNormalDistribution as S
import CombinatoryNormalDistributionReadback as SProof
import CombinatoryNormalCatalogueTelescopes as Table
import CombinatoryNormalStageAgreement as Stage
import CombinatoryRawBracket as Raw
import DependentBracketImages as I
import NativeTyping as Native

value : A.CatalogueAtom → V.Value Native.empty Atoms.empty
value (A.base (A.K a b)) = V.pack (C.Constant.term a b)
value (A.base (A.P a b)) = V.pack (C.Product.term a b)
value (A.base (A.S a b c)) = S.Distribution.value a b c
value (A.I1 a) = V.pack (C.Identity.term a)
value (A.I6 a b) = V.pack (C.SortProduct.term a b)
value (A.I7 a b) = V.pack (C.SortLambda.term a b)
value (A.P3 a b c) = V.pack (C.ProductFamily.term a b c)
value (A.classifier h) = Table.classifier h
value (A.stage s) = Table.stage s

abstract
  read-agrees : (h : A.CatalogueAtom) → N.read-term (V.Value.term (value h)) ≡ I.expand (Raw.atom-code h)
  read-agrees (A.base (A.K a b)) = C.Constant.read-agrees a b
  read-agrees (A.base (A.P a b)) = C.Product.read-agrees a b
  read-agrees (A.base (A.S a b c)) = SProof.Distribution.exact a b c
  read-agrees (A.I1 a) = C.Identity.read-agrees a
  read-agrees (A.I6 a b) = C.SortProduct.read-agrees a b
  read-agrees (A.I7 a b) = C.SortLambda.read-agrees a b
  read-agrees (A.P3 a b c) = C.ProductFamily.read-agrees a b c
  read-agrees (A.classifier h) = Stage.classifier-exact h
  read-agrees (A.stage s) = Stage.stage-exact s

module Certificate (h : A.CatalogueAtom) = Certified.Certified h (V.Value.term (value h)) (read-agrees h)
