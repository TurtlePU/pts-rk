{-# OPTIONS --cubical --safe --guardedness #-}
module PTSNormalObstruction where

-- The principal direct normalizer has the fixed-program obstruction through
-- its ACTUAL native readout. Only the separately named machine simulation
-- and external language lower bound remain parameters of the final theorem.
open import PTSPrelude
open import Cubical.Data.Empty using (⊥)
import NativeStrongReadout as Readout
import CombinatoryNormalizerRepresentationTransfer as Transfer
import CombinatoryChurchInput as ChurchInput
import CombinatoryFixedEvaluator as Fixed
import CombinatoryFixedEvaluatorLowerBound as Lower

-- These concrete input certificates include original raw typing and all four
-- annotation guards, derived by the structural source realization.
module Inputs = ChurchInput.FromReadout Readout.readout

module Direct = Transfer.FromReadout Readout.readout
open Direct public using (agrees)

module Candidate (program : Fixed.Program) (output-rank : Nat) where
  open Direct.Candidate program output-rank public using (RepresentsDirect; implements)

module External (machine-model : Lower.MachineModel) where
  private module Boundary = Lower.External machine-model

  no-fixed-normalizer : Boundary.LowerBound → (program : Fixed.Program)
    → Boundary.Simulation (Boundary.from-program program) → (output-rank : Nat)
    → Candidate.RepresentsDirect program output-rank → ⊥
  no-fixed-normalizer lower program simulation output-rank represents =
    Boundary.no-normal-representation lower program simulation output-rank
      (Candidate.implements program output-rank represents)
