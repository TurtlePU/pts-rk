{-# OPTIONS --cubical --safe --guardedness #-}
module PTSFragmentsChurchTypeLaws where

-- Type unquotation commutes with cumulative inclusion on arbitrary Church
-- inputs. The actual decoder programs are related by original beta paths.
open import PTSPrelude
open import Cubical.Data.Nat.Order using (_≤_)
open import FiniteSyntax using (Fin)
import PTSNormal as P
import PTSFragments as F
import PTSFragmentFibre as Finite
import PTSFragmentsChurchActual as Church
import FiniteSubtypeEnumeration as E
import NativeTyping as N
import NativeConfluence as Confluence
import NativeChurchChoice as Choice
import NativeFiniteChoicePrograms as Extract
import NativeFiniteChoiceTables as Tables
import BoundedReduction as R

module Inclusion {g h : Nat} (Γ : F.Con g) (r : Nat) (p : g ≤ h) where
  module Small = Church.Types Γ r
  module Large = Church.Types (F.includeCon p Γ) r
  module Map = Church.TypeInclusion Γ r p
  private
    small = Finite.Types.enumeration Γ r
    large = Finite.Types.enumeration (F.includeCon p Γ) r
  entries : (i : Fin Small.cardinality) → Large.entries (Map.table i) ≡ Small.entries i
  entries i = cong Large.value
    (E.decode-encode large (F.includeTy {Γ = Γ} p (E.decode small i)))
  extract-small : N.Term (P.length (F.readCon Γ)) → N.Term (P.length (F.readCon Γ))
  extract-small c = Extract.extract zero Small.cardinality (R.U r) Small.entries c
  extract-large : N.Term (P.length (F.readCon Γ)) → N.Term (P.length (F.readCon Γ))
  extract-large c = Extract.extract zero Large.cardinality (R.U r) Large.entries c
  extraction : (c : N.Term (P.length (F.readCon Γ)))
    → R.Steps (extract-large (Choice.map zero Small.cardinality Large.cardinality Map.table c))
        (extract-small c)
  extraction c = subst (R.Steps _) (cong (λ es → Extract.extract zero Small.cardinality (R.U r) es c)
      (funExt entries))
    (Extract.extract-map-beta zero Small.cardinality Large.cardinality Map.table (R.U r) c Large.entries)
  mapped-extraction : (c : N.Term (P.length (F.readCon Γ)))
    → R.Steps (extract-large (R.app Map.program c)) (extract-small c)
  mapped-extraction c = R.steps-trans
    (Choice.apply-steps Large.cardinality Large.entries
      (R.steps-app (Tables.unary-beta zero Small.cardinality Large.cardinality Map.table c) R.done))
    (extraction c)
  program-extraction : (c : N.Term (P.length (F.readCon Γ)))
    → R.Steps (R.app Large.program (R.app Map.program c)) (extract-small c)
  program-extraction c = R.steps-trans
    (Extract.extract-program-beta zero Large.cardinality (R.U r) (R.app Map.program c) Large.entries)
    (mapped-extraction c)
  program-square : (c : N.Term (P.length (F.readCon Γ)))
    → N.Beta (R.app Large.program (R.app Map.program c)) (R.app Small.program c)
  program-square c = Confluence.common-reduct-beta (program-extraction c)
    (Extract.extract-program-beta zero Small.cardinality (R.U r) c Small.entries)
