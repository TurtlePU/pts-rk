{-# OPTIONS --cubical --safe --guardedness #-}
module PTSNaturalAdequacy where

-- Actual four-sort displayed realization and finite-certificate correspondence.
-- Contexts remain those of the Strong QIIRT, with its computed classifier.
-- Church statements are the ranked lawful-handler certificate realization;
-- they do not assert no-junk or Leibniz equality of arbitrary Church programs.
import PTSNatural as Natural
import PTSNaturalLaws as NaturalLaws
import NativeStrongReadout as Readout
import NativeStrongOperations as Meaning
import CombinatoryOriginalOperationComparison as OriginalComparison
import CombinatoryDelayedDisplayedQuotation as Displayed
import CombinatoryDelayedDisplayedOperations as DisplayedOperations
import CombinatoryDelayedDisplayedCorrespondence as Correspondence
import CombinatoryDelayedDisplayedCoverage as AllSorts
import CombinatoryDelayedDisplayedUniqueness as Uniqueness
import CombinatoryDelayedDisplayedArities as AllArities
import CombinatoryDelayedRuleCorrespondence as Rules
import NativeChurchStrongCoverage as NativeChurch
import NativeChurchDelayedInterface as ChurchInterface

module Source = Natural
module Laws = NaturalLaws
module Original = OriginalComparison.Interpret Meaning.operations Readout.readout
  Meaning.scoped
module Display = Displayed.Interpret Meaning.operations Readout.readout Meaning.scoped
module Operations = DisplayedOperations
module Equality = Correspondence.Interpret Meaning.operations Readout.readout
  Meaning.scoped Meaning.empty-image
module Coverage = AllSorts.Interpret Meaning.operations Readout.readout
  Meaning.scoped Readout.context-extension
module Functional = Uniqueness.Interpret Meaning.operations Readout.readout
  Meaning.scoped
module Contexts = AllArities.Interpret Meaning.operations Readout.readout
  Meaning.scoped Meaning.empty-image
module Certificates = Rules.Interpret Meaning.operations Readout.readout
  Meaning.scoped Meaning.empty-image
module Church = NativeChurch.Interpret Meaning.operations Readout.readout
  Meaning.scoped Meaning.empty-image Readout.context-extension
module NativeInterface = ChurchInterface
