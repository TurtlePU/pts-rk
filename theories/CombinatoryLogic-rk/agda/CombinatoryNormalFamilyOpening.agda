{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalFamilyOpening where

-- Direct opening of a canonical universe-valued family. Its pure parser
-- exposes a function image or forms a neutral application; no evaluator is
-- run over native syntax or over a certificate.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst-filler)
open import FiniteSyntax using (fzero)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalFamily as Family
import CombinatoryFamilyOpening as Pure
import CombinatoryPrefixReannotation as Prefix
import CombinatoryMetadataCorrectness as Correct
import CombinatoryMetadataTyping as Meta
import CombinatoryNormalAlgebra as N
import NativeTyping as Native
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable n r : Nat

code : C.Context n → Nat → Nat → T.Code n → T.Code n → T.Code (suc n)
code Δ a b D E = Prefix.extract (T.universe zero) (Pure.open-family Δ a b D E)

private
  evidence-read : {Γ : Native.Context n} {Δ : C.Context n} {r : Nat} {s t : T.Code n}
    (p : s ≡ t) (e : N.TypeEvidence Γ Δ r s)
    → Meta.read (N.TypeEvidence.canonical (subst (N.TypeEvidence Γ Δ r) p e))
      ≡ Meta.read (N.TypeEvidence.canonical e)
  evidence-read {Γ = Γ} {Δ} {r = r} p e = sym
    (λ i → Meta.read (N.TypeEvidence.canonical (subst-filler (N.TypeEvidence Γ Δ r) p e i)))

module Open {n a : Nat} {Γ : Native.Context n} {Δ : C.Context n}
  (wf : Native.WellFormed Γ) (D : N.Type Γ Δ a) (b : Nat)
  (E : N.Term (N.product D (N.universe b))) where
  private
    nD = N.TypeEvidence.canonical (N.Type.evidence D)
    nE = N.TermEvidence.canonical (N.Term.evidence E)
    pD = N.TypeEvidence.proper (N.Type.evidence D)
    pE = N.TermEvidence.proper (N.Term.evidence E)
    hD = N.TypeEvidence.sorted (N.Type.evidence D)
    hE = N.TermEvidence.typed (N.Term.evidence E)
    result = Family.opening-total Δ a b (N.Type.code D) nD nE pD pE hD hE
    result-evidence : N.TypeEvidence (N.native-extension D) (N.code-extension D) b (Correct.Evaluated.output result)
    result-evidence = N.type-evidence (Correct.Evaluated.canonical result) (Correct.Evaluated.metadata result)
      (Family.opening-typed Δ a b (N.Type.code D) nD nE wf pD pE hD hE)
    code-agrees = cong (Prefix.extract (T.universe zero)) (Correct.Evaluated.computes result)
  abstract
    evidence : N.TypeEvidence (N.native-extension D) (N.code-extension D) b
      (code Δ a b (N.Type.code D) (N.Term.code E))
    evidence = subst (N.TypeEvidence (N.native-extension D) (N.code-extension D) b) (sym code-agrees) result-evidence
  type : N.Type (N.native-extension D) (N.code-extension D) b
  type = N.normal-type (code Δ a b (N.Type.code D) (N.Term.code E)) evidence
  abstract
    forward : Raw.Steps (Raw.app (Raw.shift (N.read-term E)) (Raw.var fzero)) (N.read-type type)
    forward = subst (Raw.Steps (Raw.app (Raw.shift (N.read-term E)) (Raw.var fzero)))
      (sym (evidence-read (sym code-agrees) result-evidence)) (Correct.Evaluated.reduces result)

open-family = Open.type
