{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCheckedSubstitutions where

-- Sub Γ Δ replaces Δ-variables by canonical programs in Γ. Only these
-- programs are stored relevantly; original substitution typing is recovered
-- from a deterministic finite check.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Data.Maybe using (Maybe; just; nothing; ¬just≡nothing)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.Data.Empty using (rec)
open import CombinatoryCheckedNormal using (Con; native; scope; wellformed)
import CombinatoryChecked as Checked
import CombinatoryAnnotatedCode as A
import CombinatoryNormalContexts as Context
import CombinatoryCanonicalMetadata as Canon
import CombinatoryMetadataTyping as Meta
import CombinatoryMetadataDecision as Metadata
import CombinatoryMetadataEnvironments as Env
import CombinatoryCanonicalDecision as Success
import CombinatoryFiniteChecking as Finite
import NativeTyping as Native
import NativeSubstitution as NativeSub
import NativeBidirectional as Check
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable m n : Nat

values : (Fin m → T.Code n) → Fin m → Native.Term n
values σ i = Context.read-code (σ i)

values-agree : {Γ : Con n} {σ : Fin m → T.Code n} (env : Env.Environment (scope Γ) σ)
  → Env.values env ≡ values σ
values-agree env = funExt (λ i → sym (Context.read-code-correct (env i)))

record Point (Γ : Con n) (Δ : Con m) (σ : Fin m → T.Code n) (i : Fin m) : Set where
  constructor point
  field
    canonical : Canon.Canonical (scope Γ) (σ i)
    proper : Meta.Proper (native Γ) canonical
    typed : Native.Typ (native Γ) (values σ i) (Raw.replace (values σ) (Native.lookup (native Δ) i))

Evidence : (Γ : Con n) (Δ : Con m) → (Fin m → T.Code n) → Set
Evidence Γ Δ σ = ∀ i → Point Γ Δ σ i

private
  finish : {Γ : Con n} {Δ : Con m} {σ : Fin m → T.Code n} {i : Fin m}
    → Maybe (Metadata.Metadata (native Γ) (scope Γ) (σ i))
    → Dec (Native.Typ (native Γ) (values σ i) (Raw.replace (values σ) (Native.lookup (native Δ) i)))
    → Maybe (Point Γ Δ σ i)
  finish nothing typed = nothing
  finish (just (canon , proper)) (no bad) = nothing
  finish (just (canon , proper)) (yes typed) = just (point canon proper typed)

  point-test : (Γ : Con n) (Δ : Con m) (σ : Fin m → T.Code n) (i : Fin m) → Maybe (Point Γ Δ σ i)
  point-test Γ Δ σ i = finish (Metadata.check (native Γ) (scope Γ) (σ i))
    (Check.check (wellformed Γ) (values σ i) (Raw.replace (values σ) (Native.lookup (native Δ) i)))

  finish-complete : {Γ : Con n} {Δ : Con m} {σ : Fin m → T.Code n} {i : Fin m}
    (metadata : Maybe (Metadata.Metadata (native Γ) (scope Γ) (σ i)))
    (typed : Dec (Native.Typ (native Γ) (values σ i) (Raw.replace (values σ) (Native.lookup (native Δ) i))))
    → Success.Succeeds metadata
    → Native.Typ (native Γ) (values σ i) (Raw.replace (values σ) (Native.lookup (native Δ) i))
    → Success.Succeeds (finish {Γ = Γ} {Δ} {σ} {i} metadata typed)
  finish-complete nothing typed (e , p) known = rec (¬just≡nothing (sym p))
  finish-complete (just (canon , proper)) (no bad) success known = rec (bad known)
  finish-complete (just (canon , proper)) (yes typed) success known = point canon proper typed , refl

check : (Γ : Con n) (Δ : Con m) (σ : Fin m → T.Code n) → Maybe (Evidence Γ Δ σ)
check Γ Δ σ = Finite.all (point-test Γ Δ σ)

complete : (Γ : Con n) (Δ : Con m) {σ : Fin m → T.Code n}
  (env : Env.Environment (scope Γ) σ) → Env.Proper (native Γ) env
  → NativeSub.TypedSub (native Δ) (native Γ) (Env.values env)
  → Success.Succeeds (check Γ Δ σ)
complete Γ Δ {σ} env proper typed = Finite.complete (point-test Γ Δ σ) λ i →
  finish-complete (Metadata.check (native Γ) (scope Γ) (σ i))
    (Check.check (wellformed Γ) (values σ i) (Raw.replace (values σ) (Native.lookup (native Δ) i)))
    (Metadata.complete (wellformed Γ) (env i) (proper i))
    (subst (NativeSub.TypedSub (native Δ) (native Γ)) (values-agree {Γ = Γ} env) typed i)

record Sub (Γ : Con n) (Δ : Con m) : Set where
  constructor substitution
  field
    images : Fin m → T.Code n
    .valid : Checked.Succeeds (check Γ Δ images)

evidence : {Γ : Con n} {Δ : Con m} (σ : Sub Γ Δ) → Evidence Γ Δ (Sub.images σ)
evidence {Γ = Γ} {Δ} (substitution σ p) = Checked.select (check Γ Δ σ) p

environment : {Γ : Con n} {Δ : Con m} (σ : Sub Γ Δ) → Env.Environment (scope Γ) (Sub.images σ)
environment σ i = Point.canonical (evidence σ i)

proper : {Γ : Con n} {Δ : Con m} (σ : Sub Γ Δ) → Env.Proper (native Γ) (environment σ)
proper σ i = Point.proper (evidence σ i)

typed : {Γ : Con n} {Δ : Con m} (σ : Sub Γ Δ)
  → NativeSub.TypedSub (native Δ) (native Γ) (Env.values (environment σ))
typed {Γ = Γ} {Δ} σ = subst (NativeSub.TypedSub (native Δ) (native Γ))
  (sym (values-agree {Γ = Γ} (environment σ))) (λ i → Point.typed (evidence σ i))

construct : (Γ : Con n) (Δ : Con m) (σ : Fin m → T.Code n)
  (env : Env.Environment (scope Γ) σ) → Env.Proper (native Γ) env
  → NativeSub.TypedSub (native Δ) (native Γ) (Env.values env) → Sub Γ Δ
construct Γ Δ σ env proper typed = substitution σ (Checked.witness (complete Γ Δ env proper typed))

history-refl : (Γ : Con n) (Δ : Con m) (σ : Fin m → T.Code n)
  .(p q : Checked.Succeeds (check Γ Δ σ)) → substitution {Γ = Γ} {Δ} σ p ≡ substitution σ q
history-refl Γ Δ σ p q = refl
