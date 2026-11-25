{-# OPTIONS --cubical --safe --guardedness #-}
module PTSFragmentsChurch where

-- Actual inhabitant extraction for each finite typed fibre.  The enumeration
-- contains only inhabitants of that fibre; rejected ambient codes supply no
-- branches.  A separately constructed enumeration will instantiate this API.
open import PTSPrelude
open import Cubical.Data.Nat.Order using (_≤_)
open import FiniteSyntax using (Fin)
import FiniteSubtypeEnumeration as Enum
import PTSFragments as F
import PTSNormal as P
import PTSNormalAdequacy as A
import NativeTyping as N
import NativeLeibniz as L
import BoundedReduction as R
import NativeChurchChoice as C
import NativeFiniteChoicePrograms as Extract
import NativeFiniteChoiceTables as Tables
private variable g h r n : Nat

module Types (Γ : F.Con g) (r : Nat)
  (enumeration : Enum.Enumeration (F.Ty Γ r)) where
  cardinality : Nat
  cardinality = Enum.cardinality enumeration
  native-context : N.Context (P.length (F.readCon Γ))
  native-context = A.native (F.readCon Γ)
  value : F.Ty Γ r → N.Term (P.length (F.readCon Γ))
  value T = A.read-type (F.readTy {Γ = Γ} T)
  entries : Fin cardinality → N.Term (P.length (F.readCon Γ))
  entries i = value (Enum.decode enumeration i)
  entries-typed : (i : Fin cardinality) → N.Typ native-context (entries i) (R.U r)
  entries-typed i = A.sorted (F.readTy {Γ = Γ} (Enum.decode enumeration i))
  choice : N.Term n
  choice = C.choice zero cardinality
  quote-type : F.Ty Γ r → N.Term n
  quote-type T = C.selector zero cardinality (Enum.encode enumeration T)
  quote-typed : (Δ : N.Context n) (T : F.Ty Γ r) → N.Typ Δ (quote-type T) choice
  quote-typed Δ T = C.selector-typed Δ zero cardinality (Enum.encode enumeration T)
  program : N.Term (P.length (F.readCon Γ))
  program = Extract.extract-program zero cardinality (R.U r) entries
  program-typed : N.Typ native-context program (L.arrow choice (R.U r))
  program-typed = Extract.extract-program-typed zero cardinality entries (N.universe r) entries-typed
  program-rank : Nat
  program-rank = Extract.extract-program-rank zero cardinality
  program-sorted : N.Typ native-context (L.arrow choice (R.U r)) (R.U program-rank)
  program-sorted = Extract.extract-program-sorted zero cardinality (N.universe r)
  program-quote : (T : F.Ty Γ r) → R.Steps (R.app program (quote-type T)) (value T)
  program-quote T = subst (R.Steps (R.app program (quote-type T)))
    (cong value (Enum.decode-encode enumeration T))
    (Extract.extract-program-selector zero cardinality (R.U r) entries (Enum.encode enumeration T))

module Fibre (Γ : F.Con g) (T : F.Ty Γ r)
  (enumeration : Enum.Enumeration (F.TmAt Γ T)) where

  cardinality : Nat
  cardinality = Enum.cardinality enumeration
  native-context : N.Context (P.length (F.readCon Γ))
  native-context = A.native (F.readCon Γ)
  native-type : N.Term (P.length (F.readCon Γ))
  native-type = A.read-type (F.readTy {Γ = Γ} T)
  value : F.TmAt Γ T → N.Term (P.length (F.readCon Γ))
  value t = A.read (P.embed (F.readTy {Γ = Γ} T) (F.readAt {Γ = Γ} {A = T} t))
  value-typed : (t : F.TmAt Γ T) → N.Typ native-context (value t) native-type
  value-typed t = A.typed (P.embed (F.readTy {Γ = Γ} T) (F.readAt {Γ = Γ} {A = T} t))
  entries : Fin cardinality → N.Term (P.length (F.readCon Γ))
  entries i = value (Enum.decode enumeration i)
  entries-typed : (i : Fin cardinality) → N.Typ native-context (entries i) native-type
  entries-typed i = value-typed (Enum.decode enumeration i)

  choice : N.Term n
  choice = C.choice r cardinality
  choice-rank : Nat
  choice-rank = C.rank r cardinality
  choice-sorted : (Δ : N.Context n) → N.Typ Δ choice (R.U choice-rank)
  choice-sorted Δ = C.choice-sorted Δ r cardinality
  quote-term : F.TmAt Γ T → N.Term n
  quote-term t = C.selector r cardinality (Enum.encode enumeration t)
  quote-typed : (Δ : N.Context n) (t : F.TmAt Γ T) → N.Typ Δ (quote-term t) choice
  quote-typed Δ t = C.selector-typed Δ r cardinality (Enum.encode enumeration t)

  extract : N.Term (P.length (F.readCon Γ)) → N.Term (P.length (F.readCon Γ))
  extract c = Extract.extract r cardinality native-type entries c
  extract-typed : {c : N.Term (P.length (F.readCon Γ))}
    → N.Typ native-context c choice → N.Typ native-context (extract c) native-type
  extract-typed = Extract.extract-typed r cardinality entries (A.sorted (F.readTy {Γ = Γ} T)) entries-typed
  program : N.Term (P.length (F.readCon Γ))
  program = Extract.extract-program r cardinality native-type entries
  program-typed : N.Typ native-context program (L.arrow choice native-type)
  program-typed = Extract.extract-program-typed r cardinality entries
    (A.sorted (F.readTy {Γ = Γ} T)) entries-typed
  program-rank : Nat
  program-rank = Extract.extract-program-rank r cardinality
  program-sorted : N.Typ native-context (L.arrow choice native-type) (R.U program-rank)
  program-sorted = Extract.extract-program-sorted r cardinality (A.sorted (F.readTy {Γ = Γ} T))
  extract-quote-term : (t : F.TmAt Γ T) → R.Steps (extract (quote-term t)) (value t)
  extract-quote-term t = subst (R.Steps (extract (quote-term t)))
    (cong value (Enum.decode-encode enumeration t))
    (Extract.extract-selector-beta r cardinality native-type entries (Enum.encode enumeration t))
  program-quote-term : (t : F.TmAt Γ T) → R.Steps (R.app program (quote-term t)) (value t)
  program-quote-term t = R.steps-trans
    (Extract.extract-program-beta r cardinality native-type (quote-term t) entries) (extract-quote-term t)

-- Cumulative embeddings are native finite maps, and extraction commutes on
-- arbitrary Church inputs.  This requires no claim that arbitrary native
-- choice inhabitants are selectors.
module Inclusion (Γ : F.Con g) (T : F.Ty Γ r) (p : g ≤ h)
  (small : Enum.Enumeration (F.TmAt Γ T))
  (large : Enum.Enumeration
    (F.TmAt (F.includeCon p Γ) (F.includeTy {Γ = Γ} p T))) where

  module Small = Fibre Γ T small
  module Large = Fibre (F.includeCon p Γ) (F.includeTy {Γ = Γ} p T) large
  include : F.TmAt Γ T → F.TmAt (F.includeCon p Γ) (F.includeTy {Γ = Γ} p T)
  include = F.includeAt {Γ = Γ} {A = T} p
  table : Fin Small.cardinality → Fin Large.cardinality
  table i = Enum.encode large (include (Enum.decode small i))
  program : N.Term n
  program = Tables.unary-program r Small.cardinality Large.cardinality table
  program-typed : (Δ : N.Context n)
    → N.Typ Δ program (Tables.unary-type r Small.cardinality Large.cardinality)
  program-typed Δ = Tables.unary-typed Δ r Small.cardinality Large.cardinality table
  program-rank : Nat
  program-rank = Tables.unary-rank r Small.cardinality Large.cardinality
  program-sorted : (Δ : N.Context n)
    → N.Typ Δ (Tables.unary-type r Small.cardinality Large.cardinality) (R.U program-rank)
  program-sorted Δ = Tables.unary-sorted Δ r Small.cardinality Large.cardinality
  quote-beta : (t : F.TmAt Γ T)
    → R.Steps (R.app program (Small.quote-term {n = n} t)) (Large.quote-term (include t))
  quote-beta t = subst (λ i → R.Steps (R.app program (Small.quote-term t))
      (C.selector r Large.cardinality i))
    (cong (λ t → Enum.encode large (include t)) (Enum.decode-encode small t))
    (Tables.unary-selector-beta r Small.cardinality Large.cardinality table (Enum.encode small t))
  entry-agrees : (i : Fin Small.cardinality) → Large.entries (table i) ≡ Small.entries i
  entry-agrees i = cong Large.value (Enum.decode-encode large (include (Enum.decode small i)))
  extraction : (c : N.Term (P.length (F.readCon Γ)))
    → R.Steps (Large.extract (C.map r Small.cardinality Large.cardinality table c)) (Small.extract c)
  extraction c = subst (R.Steps _) (cong (λ values → Extract.extract r Small.cardinality
      Small.native-type values c) (funExt entry-agrees))
    (Extract.extract-map-beta r Small.cardinality Large.cardinality table Small.native-type c Large.entries)
  program-extraction : (c : N.Term (P.length (F.readCon Γ)))
    → R.Steps (Large.extract (R.app program c)) (Small.extract c)
  program-extraction c = R.steps-trans
    (C.apply-steps Large.cardinality Large.entries (R.steps-app
      (Tables.unary-beta r Small.cardinality Large.cardinality table c) R.done))
    (extraction c)
