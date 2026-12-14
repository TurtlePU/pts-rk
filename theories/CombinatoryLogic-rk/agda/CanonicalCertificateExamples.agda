{-# OPTIONS --cubical --safe --guardedness #-}
module CanonicalCertificateExamples where

-- Different original typing histories give definitionally identical WHOLE
-- reconstructed records. This checks certificates after canonical data has
-- been obtained, not general source normalization or quotient adequacy.
open import PTSPrelude
import CombinatoryCanonicalCertificates as Cert
import CombinatoryCanonicalInputs as N
import CombinatoryInferredResult as Infer
import NativeTyping as Native
import BoundedReduction as Raw

private
  simple : Cert.Typing Native.empty (Infer.universe 2)
  simple = Cert.from-original (N.universe 2) (N.universe 0)
    Native.wf-empty (Native.universe 2) (Native.universe 0)

  converted : Cert.Typing Native.empty (Infer.universe 2)
  converted = Cert.from-original (N.universe 2) (N.universe 0)
    Native.wf-empty
    (Native.conversion (Native.universe 2) (Native.universe 0) Native.beta-refl)
    (Native.conversion (Native.universe 0) (Native.universe 0) Native.beta-refl)

whole-history-refl : Cert.certify Native.empty (Infer.universe 2) simple
  ≡ Cert.certify Native.empty (Infer.universe 2) converted
whole-history-refl = refl

whole-data-refl : Cert.Certified.inferred (Cert.certify Native.empty (Infer.universe 2) converted)
  ≡ Infer.universe 2
whole-data-refl = refl

import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
import FiniteSyntax as Fin
private module T = A.Syntax A.CatalogueAtom

private
  declarations : C.Context zero
  declarations ()

  identity-data : Infer.Inferred zero
  identity-data = Infer.inferred
    (C.compile-fixed declarations 0 (T.universe 0) (T.var Fin.fzero))
    (Atom.product declarations 0 0 (T.universe 0) (T.universe 0)) 1

  identity-direct : Cert.Typing Native.empty identity-data
  identity-direct = Cert.from-original
    (N.function declarations 0 (T.universe 0) (T.var Fin.fzero) (N.universe 0) (N.neutral (N.free Fin.fzero)))
    (N.product declarations 0 0 (T.universe 0) (T.universe 0) (N.universe 0) (N.universe 0))
    Native.wf-empty
    (Native.abstraction (Native.universe 0) (Native.lookup-var Fin.fzero))
    (Native.product (Native.universe 0) (Native.universe 0))

  identity-converted : Cert.Typing Native.empty identity-data
  identity-converted = Cert.from-original
    (N.function declarations 0 (T.universe 0) (T.var Fin.fzero) (N.universe 0) (N.neutral (N.free Fin.fzero)))
    (N.product declarations 0 0 (T.universe 0) (T.universe 0) (N.universe 0) (N.universe 0))
    Native.wf-empty
    (Native.conversion (Native.abstraction (Native.universe 0) (Native.lookup-var Fin.fzero))
      (Native.product (Native.universe 0) (Native.universe 0)) Native.beta-refl)
    (Native.product (Native.universe 0) (Native.universe 0))

whole-function-history-refl : Cert.certify Native.empty identity-data identity-direct
  ≡ Cert.certify Native.empty identity-data identity-converted
whole-function-history-refl = refl
