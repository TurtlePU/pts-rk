{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSProductFirst where

-- The first product prefix is the s1 case of the shared finite table.
open import PTSPrelude using (Nat)
import NativeLiteralSProductFirstTable as Table

module Build (a b c : Nat) where
  code = Table.Table.Output.code a b c Table.s1
  typed = Table.Table.Output.typed a b c Table.s1
  normal = Table.Table.Output.normal a b c Table.s1
  forward = Table.Table.forward a b c Table.s1
