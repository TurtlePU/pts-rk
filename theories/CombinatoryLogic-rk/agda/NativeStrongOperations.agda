{-# OPTIONS --cubical --safe --guardedness #-}
module NativeStrongOperations where

-- Actual ordinary operation semantics of the accepted Strong interpretation.
-- All point laws were proved in NativeStrongReadout from its native graph.
import NativeStrongReadout as Readout
import NativeStrongOperationAssembly as Assembly

module Actual = Assembly.Assemble Readout.target Readout.laws
open Actual public using
  (code-agrees; abstraction-agrees; operations; scoped; empty-image)
