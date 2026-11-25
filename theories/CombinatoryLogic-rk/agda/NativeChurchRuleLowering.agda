{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchRuleLowering where

-- Original public interface, now an actual instance of the shared native
-- rule-map algebra.  All executable terms remain definitionally identical.
import NativeChurchRuleMapping as Mapping
import NativeChurchTreeLowering as Tree

mapping : Mapping.TreeMap
mapping = record
  { input-rank = Tree.input-rank
  ; lower = Tree.lower
  ; lower-typed = Tree.lower-typed
  ; replace = Tree.replace
  ; rename = Tree.rename
  ; congruence = Tree.congruence
  ; leaf-beta = Tree.leaf-beta
  ; node-beta = Tree.node-beta
  ; program = Tree.program
  ; program-typed = Tree.program-typed
  ; program-beta = Tree.program-beta
  }
module Programs = Mapping.With mapping
open Programs public
