{-# OPTIONS --cubical --safe --guardedness #-}
module NormalCertificateExamples where

-- Complete intrinsic Type/Term records, including canonical metadata and
-- normalized type indices, across distinct original conversion histories.
open import PTSPrelude
import CombinatoryAnnotatedBracket as C
import CombinatoryNormalAlgebra as N
import CombinatoryNormalCertificates as R
import NativeTyping as Native
import CombinatoryNormalContexts as Context

private
  Δ : C.Context zero
  Δ = Context.declarations Context.empty
  U : N.Type Native.empty Δ zero
  U = N.universe 0
  A : N.Type Native.empty Δ 1
  A = N.product U (N.weaken-type U U)
  t : N.Term A
  t = N.function U (N.newest U)

  A′ : N.Type Native.empty Δ 1
  A′ = N.normal-type (N.Type.code A)
    (N.type-evidence (N.TypeEvidence.canonical (N.Type.evidence A))
      (N.TypeEvidence.proper (N.Type.evidence A))
      (Native.conversion (N.TypeEvidence.sorted (N.Type.evidence A)) (Native.universe 1) Native.beta-refl))
  t′ : N.Term A′
  t′ = N.normal-term (N.Term.code t)
    (N.term-evidence (N.TermEvidence.canonical (N.Term.evidence t))
      (N.TermEvidence.proper (N.Term.evidence t))
      (Native.conversion (N.TermEvidence.typed (N.Term.evidence t))
        (N.TypeEvidence.sorted (N.Type.evidence A′)) Native.beta-refl))

whole-type-history-refl : R.repack-type Native.wf-empty A ≡ R.repack-type Native.wf-empty A′
whole-type-history-refl = refl

whole-term-history-refl : R.repack-term Native.wf-empty t ≡ R.repack-term Native.wf-empty t′
whole-term-history-refl = refl

private
  x : N.Term U
  x = N.as-term (N.universe 3)
  applied = N.application Native.wf-empty U (N.weaken-type U U) t x

whole-application-beta-refl : R.repack-term Native.wf-empty applied ≡ R.repack-term Native.wf-empty x
whole-application-beta-refl = refl


whole-context-history-refl : Context.extension Context.empty-context A
  ≡ Context.extension Context.empty-context A′
whole-context-history-refl = refl

context-index-history-refl : Context.native (Context.extension Context.empty-context A)
  ≡ Context.native (Context.extension Context.empty-context A′)
context-index-history-refl = refl
