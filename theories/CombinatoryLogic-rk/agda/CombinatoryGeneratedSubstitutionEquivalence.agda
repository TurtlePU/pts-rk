{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryGeneratedSubstitutionEquivalence where

-- Fundamental soundness and completeness of independent dependent tuples.
-- Both translations retain exactly the supplied image function.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as Stage
import CombinatoryGeneratedNormal as G
import CombinatoryGeneratedEquivalence as E
import CombinatoryGeneratedSubstitutions as S
import CombinatoryNormalDeduction as Source
import CombinatoryNormalDeductionSound as Sound
import CombinatoryNormalGeneratedCompleteness as Complete
import CombinatoryNormalContextData as Data
import CombinatoryNormalContexts as Context
import CombinatoryNormalAlgebra as N
import CombinatoryAnnotatedCode as A
import CombinatoryChecked as Check
import CombinatoryCheckedNormal as K
import CombinatoryCheckedSubstitutions as KS
import CombinatoryCheckedComprehension as C
import CombinatoryCheckedReindexing as Action
import CombinatoryMetadataWitnesses as Witness
import CombinatoryMetadataEnvironments as Env
import CombinatoryCanonicalDecision as Success
import NativeSubstitution as NativeSub
import NativeInversion as Inversion
private module T = A.Syntax A.CatalogueAtom
private variable n m r : Nat

private
  context : (Γ : Data.Telescope n) → Context.Evidence Γ → K.Con n
  context Γ e = K.from-context (Context.context Γ e)

  environment : {Γ : K.Con n} {Δ : K.Con m} {σ : Fin m → T.Code n}
    → KS.Evidence Γ Δ σ → Env.Environment (K.scope Γ) σ
  environment p i = KS.Point.canonical (p i)
  proper : {Γ : K.Con n} {Δ : K.Con m} {σ : Fin m → T.Code n}
    (p : KS.Evidence Γ Δ σ) → Env.Proper (K.native Γ) (environment p)
  proper p i = KS.Point.proper (p i)
  typed : {Γ : K.Con n} {Δ : K.Con m} {σ : Fin m → T.Code n}
    (p : KS.Evidence Γ Δ σ) → NativeSub.TypedSub (K.native Δ) (K.native Γ) (Env.values (environment p))
  typed {Γ = Γ} {Δ} p = subst (NativeSub.TypedSub (K.native Δ) (K.native Γ))
    (sym (KS.values-agree {Γ = Γ} (environment p))) (λ i → KS.Point.typed (p i))

  accepts : {Γ : K.Con n} {Δ : K.Con m} {σ : Fin m → T.Code n}
    → KS.Evidence Γ Δ σ → Success.Succeeds (KS.check Γ Δ σ)
  accepts {Γ = Γ} {Δ} p = KS.complete Γ Δ (environment p) (proper p) (typed p)
  construct : {Γ : K.Con n} {Δ : K.Con m} {σ : Fin m → T.Code n}
    → KS.Evidence Γ Δ σ → KS.Sub Γ Δ
  construct {σ = σ} p = KS.substitution σ (Check.witness (accepts p))

  argument : {Γ : Data.Telescope n} {D t : T.Code n} (e : Context.Evidence Γ)
    → Source.Has Γ r D t → (A : K.Ty (context Γ e) r) → D ≡ K.Ty.code A → K.Tm A
  argument {D = D} {t} e p A eq = K.from-term {A = A} (N.convert
    {A = N.normal-type D (Sound.Meaning.classifier h)} (K.backend-type A)
    (Inversion.beta-path (Witness.same-read (N.TypeEvidence.canonical (Sound.Meaning.classifier h))
      (N.TypeEvidence.canonical (K.type-evidence A)) eq)) (N.normal-term t (Sound.Meaning.subject h)))
    where h = Sound.has e p

interpret : {Γ : Data.Telescope n} {Δ : Data.Telescope m} {σ : Fin m → T.Code n}
  (eΓ : Context.Evidence Γ) (eΔ : Context.Evidence Δ) → S.Valid Γ Δ σ
  → KS.Evidence (context Γ eΓ) (context Δ eΔ) σ
interpret eΓ eΔ S.empty ()
interpret {Γ = Γ} {Δ = Data.extend Δ r D} eΓ (eΔ , _) (S.extend p pD px) = KS.evidence
  (C.pair domain tail (argument eΓ px (Action.reindex-type tail domain) refl))
  where
  tail = construct (interpret eΓ eΔ p)
  domain : K.Ty (context Δ eΔ) r
  domain = K.from-type (N.normal-type D (Sound.form eΔ pD))

private
  complete-telescope : (Γ : K.Con n) (Δ : Data.Telescope m) (eΔ : Context.Evidence Δ)
    (σ : KS.Sub Γ (context Δ eΔ)) → S.Valid (K.Con.telescope Γ) Δ (KS.Sub.images σ)
  complete-telescope Γ Data.empty eΔ σ = subst (S.Valid (K.Con.telescope Γ) Data.empty)
    (funExt λ ()) S.empty
  complete-telescope Γ (Data.extend Δ r D) (eΔ , pD) σ =
    subst (S.Valid (K.Con.telescope Γ) (Data.extend Δ r D))
      (funExt λ i → Stage.fin-cases (λ i → S.snoc (KS.Sub.images tail) (K.Tm.code last) i ≡ KS.Sub.images σ i) i refl (λ _ → refl))
      (S.extend (complete-telescope Γ Δ eΔ tail)
        (Complete.form (Complete.context eΔ) pD)
        (Complete.term (Complete.context (K.context-evidence Γ))
          (K.backend-type (Action.reindex-type tail domain)) (K.backend-term last)))
    where
    domain : K.Ty (context Δ eΔ) r
    domain = K.from-type (N.normal-type D pD)
    tail = C.first domain σ
    last = C.second domain σ

complete : {Γ : K.Con n} {Δ : K.Con m} (σ : KS.Sub Γ Δ)
  → S.Valid (K.Con.telescope Γ) (K.Con.telescope Δ) (KS.Sub.images σ)
complete {Γ = Γ} {Δ} σ = complete-telescope Γ (K.Con.telescope Δ) (K.context-evidence Δ) σ

substitution : {Γ : G.Con n} {Δ : G.Con m} → S.Sub Γ Δ → KS.Sub (E.context Γ) (E.context Δ)
substitution {Γ = Γ} {Δ} (S.substitution σ p) = KS.substitution σ (Check.witness
  (accepts (interpret (K.context-evidence (E.context Γ)) (K.context-evidence (E.context Δ)) p)))
from-substitution : {Γ : K.Con n} {Δ : K.Con m} → KS.Sub Γ Δ → S.Sub (E.from-context Γ) (E.from-context Δ)
from-substitution σ = S.substitution (KS.Sub.images σ) (complete σ)

section : {Γ : G.Con n} {Δ : G.Con m} (σ : S.Sub Γ Δ) → from-substitution (substitution σ) ≡ σ
section σ = refl
retraction : {Γ : K.Con n} {Δ : K.Con m} (σ : KS.Sub Γ Δ) → substitution (from-substitution σ) ≡ σ
retraction σ = refl
