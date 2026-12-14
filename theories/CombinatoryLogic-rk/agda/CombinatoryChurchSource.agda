{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryChurchSource where

-- The Strong quotient is represented relationally in the native Church
-- setoid. Raw trees are never chosen from propositional representation.
-- The only semantic parameter is the ordinary source/native readout; finite
-- literal equality and its actual Church proof program are derived below.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (substRefl)
open import FiniteSyntax using (Fin)
import Cubical.HITs.PropositionalTruncation as PT
open PT using (∥_∥₁; ∣_∣₁; squash₁)
import StrongCombinatory as C
import AnnotatedCombinatorySource as Annotated
import CombinatoryRepresentationExistence as Exists
import CombinatoryRepresentationFrames as Frames
import CombinatoryRepresentationGraph as Graph
import CombinatoryQuotientTypeCodes as Codes
import CombinatoryRealizationRawSoundness as Sound
import CombinatoryLiteralPatterns as Literal
import CombinatoryLiteralEquality as Equality
import CombinatoryLiteralEqualityOriginal as Complete
import CombinatoryDataTree as Data
import CombinatoryHeadRules as Rules
import NativeChurchTree as Tree
import NativeChurchLiteralEquality as Church
import NativeChurchLiteralRealization as Realization
import NativeChurchLiteralSetoid as Setoid
import NativeChurchRuleMethods as Methods
import NativeTyping as N
import NativeInversion as Inversion
import BoundedReduction as R
private module S = Annotated.CatalogueSource
private variable m n s : Nat

-- Actual source representability supplies the carrier without any native
-- interpretation. Its truncation is retained rather than choosing a tree.
represented : (Ω : S.Context n) (t : C.Tm (S.world Ω)) → Exists.Coded Ω t
represented {n} Ω t = subst (Exists.Coded Ω) (substRefl {B = C.Tm} t)
  (Graph.terms t (Frames.frame n Ω refl))

type-represented : (Ω : S.Context n) {r : Nat} (A : C.Ty (S.world Ω) r)
  → Exists.Coded Ω (Codes.code A)
type-represented Ω A = represented Ω (Codes.code A)

encoding : (r : Nat) → S.Code n → N.Term m
encoding r t = Tree.encode r (Data.literal (Literal.erase t))
encoding-typed : (Δ : N.Context m) (r : Nat) (t : S.Code n)
  → N.Typ Δ (encoding r t) (Tree.code-type r)
encoding-typed Δ r t = Tree.encode-typed Δ r (Data.literal (Literal.erase t))

module Interpret (readout : Sound.Readout) where
  module I = Sound.Readout readout
  module Raw = Sound.Interpret readout

  -- This one theorem covers every current source quotient equation, not
  -- merely a chosen list of constructor instances.
  equation : {Ω : S.Context n} {t u : S.Code n} {v w : C.Tm (S.world Ω)}
    → S.Realizes Ω t v → S.Realizes Ω u w → v ≡ w
    → Equality._≈_ (Literal.erase t) (Literal.erase u)
  equation {Ω = Ω} {v = v} {w = w} rt ru p =
    let left = Raw.realize rt
        right = Raw.realize ru
    in Complete.complete (I.wellformed Ω)
      (Sound.Input.coherent (Raw.Result.checked left))
      (Sound.Input.coherent (Raw.Result.checked right))
      (N.beta-trans (Raw.Result.agrees left)
        (N.beta-trans (Inversion.beta-path (cong (I.subject Ω) p))
          (N.beta-sym (Raw.Result.agrees right))))

  -- Different raw representatives of the same quotient inhabitant therefore
  -- have an actual equality program in the selected native setoid.
  proof : (r q : Nat) {Ω : S.Context n} {t u : S.Code n} {v w : C.Tm (S.world Ω)}
    → S.Realizes Ω t v → S.Realizes Ω u w → v ≡ w → N.Term m
  proof r q rt ru p = Church.program r q (equation rt ru p)

  proof-typed : (Δ : N.Context m) (r q : Nat) {Ω : S.Context n}
    {t u : S.Code n} {v w : C.Tm (S.world Ω)}
    (rt : S.Realizes Ω t v) (ru : S.Realizes Ω u w) (p : v ≡ w)
    → N.Typ Δ (proof r q rt ru p) (Setoid.relation r q (encoding r t) (encoding r u))
  proof-typed Δ r q rt ru p = Realization.realized Δ r q (equation rt ru p)

  -- Type paths use the uniquely determined actual source codes, with their
  -- guards and decoding equations supplied by QuotientTypeCodes.
  type-equation : {Ω : S.Context n} {a : Nat} {A B : C.Ty (S.world Ω) a}
    {t u : S.Code n} → S.Realizes Ω t (Codes.code A) → S.Realizes Ω u (Codes.code B)
    → A ≡ B → Equality._≈_ (Literal.erase t) (Literal.erase u)
  type-equation rt ru p = equation rt ru (cong Codes.code p)

  eliminate : (r q : Nat) {Ω : S.Context n} {t u : S.Code n} {v w : C.Tm (S.world Ω)}
    → S.Realizes Ω t v → S.Realizes Ω u w → v ≡ w
    → N.Term m → (Fin 67 → N.Term m) → N.Term m
  eliminate r q rt ru p motive methods = Church.eliminate (proof r q rt ru p) motive methods

  eliminate-typed : {Δ : N.Context m} (r q : Nat) {Ω : S.Context n}
    {t u : S.Code n} {v w : C.Tm (S.world Ω)}
    (rt : S.Realizes Ω t v) (ru : S.Realizes Ω u w) (p : v ≡ w)
    (motive : N.Term m) (methods : Fin 67 → N.Term m)
    → N.Typ Δ motive (Methods.predicate r q)
    → ((i : Fin 67) → N.Typ Δ (methods i) (Methods.method r (Rules.rules i) motive))
    → N.Typ Δ (eliminate r q rt ru p motive methods)
        (R.app motive (Tree.encode r (Church.index (Literal.erase t) (Literal.erase u))))
  eliminate-typed {Δ = Δ} r q rt ru p motive methods hm hs =
    Church.eliminate-typed r q methods (Church.typed Δ r q (equation rt ru p)) hm hs

  eliminate-beta : (r q : Nat) {Ω : S.Context n} {t u : S.Code n} {v w : C.Tm (S.world Ω)}
    (rt : S.Realizes Ω t v) (ru : S.Realizes Ω u w) (p : v ≡ w)
    (σ : Fin s → N.Term m) (motive : N.Term m) (methods : Fin 67 → N.Term m)
    → R.Steps (Church.eliminate (R.replace σ (proof r q rt ru p)) motive methods)
        (Church.result r q (equation rt ru p) σ motive methods)
  eliminate-beta r q rt ru p σ motive methods = Church.beta r q (equation rt ru p) σ motive methods
