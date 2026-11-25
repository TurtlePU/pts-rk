{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalSourceLaws where

-- The strengthened induction certifies the already selected pure outputs.
-- Original native certificates and computation are unchanged.
open import PTSPrelude
open import Cubical.Data.Maybe using (Maybe; just)
open import Cubical.Data.Nat.Order using (≤-refl)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryAnnotatedOpening as Opening
import CombinatoryRawBracket as Erase
import CombinatoryPrefixReannotation as Prefix
import CombinatoryMetadataEnvironments as Env
import CombinatoryMetadataCorrectness as Old
import CombinatoryMetadataDerivation as D
import CombinatorySourceComputationLaws as Laws
import CombinatorySourceEquality as Eq
import CombinatoryNormalAlgebra as N
import DependentBracketImages as I
import NativeTyping as Native
private module T = A.Syntax A.CatalogueAtom
private variable n a b : Nat
open I using (_·_)

same-output : {Γ : Native.Context n} {Δ : C.Context n} {run : Maybe (T.Code n)}
  {source : Native.Term n} {program : I.Code n}
  (d : D.Evaluated Γ Δ run source program) (e : Old.Evaluated Γ Δ run source)
  → D.Evaluated.output d ≡ Old.Evaluated.output e
same-output d e = cong (Prefix.extract (D.Evaluated.output d))
  (sym (D.Evaluated.computes d) ∙ Old.Evaluated.computes e)

equation-for : {Γ : Native.Context n} {Δ : C.Context n} {run : Maybe (T.Code n)}
  {source : Native.Term n} {program : I.Code n}
  (d : D.Evaluated Γ Δ run source program) (e : Old.Evaluated Γ Δ run source)
  → Eq._≈_ program (Erase.erase (Old.Evaluated.output e))
equation-for {program = program} d e = subst (λ t → Eq._≈_ program (Erase.erase t))
  (same-output d e) (D.Evaluated.equation d)

-- Extraction depends only on run; its successful value is independent of
-- which correctness derivation supplied the proof.
extracted : {Γ : Native.Context n} {Δ : C.Context n} {run : Maybe (T.Code n)}
  {source : Native.Term n} {program : I.Code n} (fallback : T.Code n)
  (d : D.Evaluated Γ Δ run source program)
  → Eq._≈_ program (Erase.erase (Prefix.extract fallback run))
extracted {program = program} fallback d = subst (λ t → Eq._≈_ program (Erase.erase t))
  (sym (cong (Prefix.extract fallback) (D.Evaluated.computes d))) (D.Evaluated.equation d)

instantiation : {Γ : Native.Context n} {Δ : C.Context n}
  (wf : Native.WellFormed Γ) (A : N.Type Γ Δ a)
  (B : N.Type (N.native-extension A) (N.code-extension A) b) (x : N.Term A)
  → Eq._≈_ (Laws.replace-code (Opening.single (N.Term.code x)) (N.Type.code B))
      (Erase.erase (N.Type.code (N.instantiate wf A B x)))
instantiation {a = a} {Δ = Δ} wf A B x = extracted (T.universe zero) result
  where
  nx = N.TermEvidence.canonical (N.Term.evidence x)
  hx = N.TermEvidence.typed (N.Term.evidence x)
  hA = N.TypeEvidence.sorted (N.Type.evidence A)
  env = Env.single Δ nx
  result = D.total a Δ env (N.TypeEvidence.canonical (N.Type.evidence B)) wf
    (N.TypeEvidence.proper (N.Type.evidence B))
    (Env.single-proper Δ nx (N.TermEvidence.proper (N.Term.evidence x)))
    (Env.single-bound Δ nx a ≤-refl (N.read-type A , hx , hA))
    (Env.single-typed Δ nx hx) (N.TypeEvidence.sorted (N.Type.evidence B))

application : {Γ : Native.Context n} {Δ : C.Context n}
  (wf : Native.WellFormed Γ) (A : N.Type Γ Δ a)
  (B : N.Type (N.native-extension A) (N.code-extension A) b)
  (f : N.Term (N.product A B)) (x : N.Term A)
  → Eq._≈_ (Erase.erase (N.Term.code f) · Erase.erase (N.Term.code x))
      (Erase.erase (N.Term.code (N.application wf A B f x)))
application {a = a} {b = b} {Δ = Δ} wf A B f x = extracted
  (T.application a b (N.Type.code A) (C.compile-fixed Δ a (N.Type.code A) (N.Type.code B))
    (N.Term.code f) (N.Term.code x)) result
  where
  module OldApplication = N.Application wf A B f x
  open OldApplication using (nA; nB; nf; nx; hA; hB; hf; hx)
  result = D.application-total Δ a b (N.Type.code A) (N.Type.code B) nA nB nf nx wf
    (N.TypeEvidence.proper (N.Type.evidence A)) (N.TypeEvidence.proper (N.Type.evidence B))
    (N.TermEvidence.proper (N.Term.evidence f)) (N.TermEvidence.proper (N.Term.evidence x)) hA hB hf hx
