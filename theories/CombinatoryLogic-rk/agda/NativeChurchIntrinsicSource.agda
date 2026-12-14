{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchIntrinsicSource where

-- Actual source-indexed Church proof programs for contexts, represented types,
-- represented terms and genuine substitutions with finite realized images.
-- The only semantic parameters are the ordinary Readout and its extension
-- computation law. Raw typing/coherence and all finite certificate compilers
-- are constructed in the imported theorems, never assumed here.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Data.Unit using (Unit)
import NativeTyping as N
import StrongCombinatory as Q
import AnnotatedCombinatorySource as A
import CombinatoryRealizedAlgebra as R
import CombinatoryRealizationRawSoundness as Sound
import CombinatoryIntrinsicCertificates as C
import CombinatoryIntrinsicRuleProofs as Proof
import CombinatoryIntrinsicSource as Source
import CombinatoryIntrinsicSourceSubstitution as SourceSub
import NativeChurchIntrinsicCertificates as Native
import CombinatoryChurchSource as Carrier
import CombinatoryLiteralPatterns as Literal
import CombinatoryEqualityRules as Equality
import CombinatoryEqualityCertificates as EqualityProofs
import CombinatoryHeadRules as Heads
import CombinatoryExpansionRules as Expansion
import CombinatoryIntrinsicRules as Rules
import CombinatoryDataTree as Data
import ChurchRuleSyntax as Rule
import ChurchRuleExtension as Extension
private module S = A.CatalogueSource

module Interpret (readout : Sound.Readout)
  (extend-point : ∀ {n} (Ω : S.Context n) (r : Nat) (D : S.Code n) (v : Q.Tm (S.world Ω))
    (rd : S.Realizes Ω D v) (p : Q.tyOf v ≡ (zero , Q.U r))
    → Sound.Readout.context readout (S.extend Ω r D v rd p)
      ≡ N.extend (Sound.Readout.context readout Ω) (Sound.Readout.subject readout Ω v)) where
  private
    module Transfer = Source.Interpret readout extend-point
    module Substitution = SourceSub.Interpret readout extend-point

  data Judgment : Set where
    con : ∀ {n} → S.Context n → Judgment
    ty : ∀ {n r} {Ω : S.Context n} {D : S.Code n} → R.Type Ω r D → Judgment
    tm : ∀ {n r} {Ω : S.Context n} {D t : S.Code n} {A : R.Type Ω r D} → R.Term A t → Judgment
    arrow : ∀ {n m} (Ω : S.Context n) (Ψ : S.Context m)
      (σ : Q.Sub (S.world Ω) (S.world Ψ)) (codes : C.Images n m)
      → ((i : Fin m) → S.Realizes Ω (C.at codes i) (Q.subTm (S.environment Ψ i) σ)) → Judgment

  intrinsic : Judgment → Proof.Judgment
  intrinsic (con Ω) = Proof.con (Source.context Ω)
  intrinsic (ty {r = r} {Ω} {D} A) = Proof.ty (Source.context Ω) r D
  intrinsic (tm {r = r} {Ω} {D} {t} x) = Proof.tm (Source.context Ω) t r D
  intrinsic (arrow Ω Ψ σ codes variables) = Proof.arrow (Source.context Ω) (Source.context Ψ) codes

  certificate : (J : Judgment) → Proof.Certificate (intrinsic J)
  certificate (con Ω) = Transfer.Bridge.good (Transfer.contexts Ω)
  certificate (ty A) = Transfer.type A
  certificate (tm t) = Transfer.term t
  certificate (arrow Ω Ψ σ codes variables) = Substitution.substitution Ω Ψ σ codes variables

  -- All native code, original typing, and handler beta theorems specialize
  -- the SAME fixed 128-method Church family and the actual derived proofs.
  module Realization = Native.Church.Certificates Judgment (λ J → Proof.index (intrinsic J))
    (λ _ → Unit) (λ J _ → Proof.represented (intrinsic J) (certificate J))
  open Realization public

  -- Quotient equations share the same method telescope as all four sorts.
  -- Actual source paths supply these certificates through the proved raw
  -- interpretation, so changing a representative is explicitly law-respecting.
  data Equation : Set where
    equation : ∀ {n} {Ω : S.Context n} {t u : S.Code n} {v w : Q.Tm (S.world Ω)}
      → S.Realizes Ω t v → S.Realizes Ω u w → v ≡ w → Equation

  equation-index : Equation → Data.Tree
  equation-index (equation {t = t} {u} rt ru p) =
    Equality.equation (Data.literal (Literal.erase t)) (Data.literal (Literal.erase u))

  equation-certificate : (e : Equation) → Rule.Derivation Rules.rules (equation-index e)
  equation-certificate (equation rt ru p) = Extension.extend Expansion.schemas Rules.new-schemas
    (Extension.extend Heads.schemas Expansion.new-schemas
      (EqualityProofs.represented (Carrier.Interpret.equation readout rt ru p)))

  module EqualityRealization = Native.Church.Certificates Equation equation-index
    (λ _ → Unit) (λ e _ → equation-certificate e)
