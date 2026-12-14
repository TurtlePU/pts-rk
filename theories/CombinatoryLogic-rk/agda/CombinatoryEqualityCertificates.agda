{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryEqualityCertificates where

-- The complete finite table instance: every literal equality constructor,
-- including fixed reconstruction and simultaneous substitution, is compiled.
open import PTSPrelude
import CombinatoryAnnotatedCode as A
import CombinatoryCanonicalCatalogue as Catalogue
import CombinatoryLiteralPatterns as P
import CombinatoryLiteralEquality as Eq
import CombinatoryLiteralReadback as L
import CombinatoryLiteralReadbackProofs as Read
import CombinatoryLiteralHeads as H
import CombinatoryLiteralHeadProofs as HP
import CombinatoryEqualityRules as E
import CombinatoryEqualityRuleProofs as Proof
import CombinatoryHeadRules as Rules
import CombinatoryHeadRuleProofs as Heads
import CombinatoryDataTree as D
import ChurchRuleExtension as Extension
import ChurchRuleSyntax as R
private variable n : Nat

head-readback : (h : A.CatalogueAtom) → L.Reads (P.erase (Catalogue.canonical h)) (H.head {zero} h)
head-readback h = subst (L.Reads (P.erase (Catalogue.canonical h)))
  (Read.native-injective (Read.head-exact h ∙ sym (HP.native-head h))) (Read.head h)

private
  module Actual = Proof.Into.FixedHeads Rules.rules (Extension.include 29)
    (Extension.agrees E.schemas Rules.new-schemas) (H.head {zero}) head-readback Heads.head

represented : {t u : P.Code n} → Eq._≈_ t u
  → R.Derivation Rules.rules (E.equation (D.literal t) (D.literal u))
represented = Actual.represented
