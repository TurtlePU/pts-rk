{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCheckedTraversalSoundness where

-- Public soundness targets the exact checked value returned by the pure
-- executor. No typing of a raw expansion is recovered by reversing beta.
open import PTSPrelude
open import CombinatoryCheckedNormal
import CombinatoryCheckedTraversal as Direct
import CombinatoryCheckedValues as Values
import CombinatoryCheckedConversion as Read
import CombinatoryNormalTraversal as Run
import CombinatoryNormalInferredEvidence as Evidence
import CombinatoryNormalAlgebra as N
import CombinatoryNormalValues as V
import CombinatoryInferredResult as Infer
import CombinatoryNativeAnnotations as Ann
import CombinatoryAnnotatedCode as A
import CombinatoryRawBracket as Erase
import CombinatorySourceEquality as Eq
import CombinatoryMetadataWitnesses as Witness
import NativeTyping as Native
import NativeConfluence as Confluence
import NativeInversion as Inversion
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

module Result {n : Nat} (Γ : Con n) (t : T.Code n) (r : Run.Result (native Γ) (scope Γ) t) where
  output = Values.make Γ (Run.execute (scope Γ) t) (Evidence.from-result r)
  abstract
    reading : Read.read-term (Values.Value.term output) ≡ N.read-term (V.Value.term (Run.Result.value r))
    reading = Witness.same-read
      (N.TermEvidence.canonical (term-evidence (Values.Value.term output)))
      (N.TermEvidence.canonical (N.Term.evidence (V.Value.term (Run.Result.value r))))
      (sym (cong Infer.Inferred.term (Run.Result.computes r)))

    forward : Raw.Steps (Ann.expand t) (Read.read-term (Values.Value.term output))
    forward = subst (Raw.Steps (Ann.expand t)) (sym reading) (Run.Result.forward r)

    source : Eq._≈_ (Erase.erase t) (Erase.erase (Tm.code (Values.Value.term output)))
    source = subst (λ u → Eq._≈_ (Erase.erase t) (Erase.erase u))
      (cong Infer.Inferred.term (Run.Result.computes r)) (Run.Result.source r)

forward : (Γ : Con n) (t : T.Code n) (c : Ann.Coherent (native Γ) t)
  → Raw.Steps (Ann.expand t) (Read.read-term (Values.Value.term (Direct.normalize Γ t c)))
forward Γ t c = Result.forward Γ t (Run.complete (wellformed Γ) (Direct.declarations Γ) c)

source : (Γ : Con n) (t : T.Code n) (c : Ann.Coherent (native Γ) t)
  → Eq._≈_ (Erase.erase t) (Erase.erase (Tm.code (Values.Value.term (Direct.normalize Γ t c))))
source Γ t c = Result.source Γ t (Run.complete (wellformed Γ) (Direct.declarations Γ) c)

reflect : (Γ : Con n) (t u : T.Code n) (ct : Ann.Coherent (native Γ) t) (cu : Ann.Coherent (native Γ) u)
  → Direct.normalize Γ t ct ≡ Direct.normalize Γ u cu → Native.Beta (Ann.expand t) (Ann.expand u)
reflect Γ t u ct cu eq = Native.beta-trans (Confluence.steps-beta (forward Γ t ct))
  (Native.beta-trans (Inversion.beta-path (cong (λ v → Read.read-term (Values.Value.term v)) eq))
    (Native.beta-sym (Confluence.steps-beta (forward Γ u cu))))
