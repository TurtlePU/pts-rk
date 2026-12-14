{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchIntrinsicCertificates where

-- ACTUAL original-PTS Church realization of all four independent certificate
-- sorts. These are instantiations of constructed generic native terms and
-- proofs, not a handler/encoding hypothesis. The table has 128 fixed methods:
-- the full 67 equality/image/head methods plus 61 expansion/typing methods.
-- Formation, constructors, dependent elimination of every native inhabitant,
-- and forward beta are exposed together. Ranks depend on the fixed table and
-- external carrier/motive ranks, not certificate depth. No parametricity,
-- native equality of Church functions, eta or no-junk principle is asserted.
import CombinatoryIntrinsicRules as Rules
import CombinatoryIntrinsicRuleProofs as Proofs
import NativeChurchCertificateInterface as Interface

-- Keep the native telescope algebra generic through its proof boundary.
-- Specializing each dependent theorem separately expands the 128-rule type
-- repeatedly during elaboration, despite identical executable terms.
module Church = Interface.Table Rules.rules
open Church public
module Certified = Church.Certificates
  Proofs.Judgment Proofs.index Proofs.Certificate Proofs.represented
open Certified public
