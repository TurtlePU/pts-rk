{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryMetadataDerivation where

-- Correctness for hereditary substitution with canonical metadata. The
-- internal Contract is strictly a smaller-rank induction hypothesis. Original
-- typing of all metadata is retained in the result alongside the exact code.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Data.Maybe using (Maybe; just; nothing)
open import Cubical.Data.Maybe.Properties using (¬nothing≡just)
open import Cubical.Data.Empty using (rec)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-refl; ≤-trans)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
import CombinatoryAnnotatedOpening as O
import CombinatoryCanonicalInputs as N
import CombinatoryCanonicalMetadata as Canon
import CombinatoryMetadataTyping as Meta
import CombinatoryMetadataEnvironments as Env
import CombinatoryHereditaryEnvironments as OldEnv
import CombinatoryMetadataHereditary as M
import CombinatoryHereditary as H
import CombinatoryHereditaryComputation as Compute
import CombinatoryHereditaryViews as Views
import NativeTyping as Native
import NativeRanks as Rank
import NativeInversion as Inversion
import NativeSubstitution as Sub
import NativeConfluence as Confluence
import NativePreservation as Preservation
import BoundedReduction as Raw
import CombinatorySourceComputationLaws as Laws
import CombinatorySourceEquality as Eq
import CombinatoryRawBracket as Erase
import DependentBracketImages as I
open I using (_·_)
private module T = A.Syntax A.CatalogueAtom
private variable m n : Nat

record Evaluated (Γ : Native.Context n) (Δ : C.Context n)
  (run : Maybe (T.Code n)) (source : Native.Term n) (program : I.Code n) : Set where
  constructor evaluated
  field
    output : T.Code n
    canonical : Canon.Canonical Δ output
    metadata : Meta.Proper Γ canonical
    computes : run ≡ just output
    reduces : Raw.Steps source (Meta.read canonical)
    equation : Eq._≈_ program (Erase.erase output)
open Evaluated

typed : {Γ : Native.Context n} {Δ : C.Context n} {run : Maybe (T.Code n)} {source V : Native.Term n} {program : I.Code n}
  → Native.WellFormed Γ → Native.Typ Γ source V → (result : Evaluated Γ Δ run source program)
  → Native.Typ Γ (Meta.read (canonical result)) V
typed wf ht result = Preservation.subject-reductions wf ht (reduces result)

Contract : Nat → H.Operation → Set
Contract r lower = ∀ {m n} {Γ : Native.Context m} {Γ′ : Native.Context n} {Ψ : C.Context m}
  {σ : Fin m → T.Code n} {t : T.Code m} {V : Native.Term m}
  (Δ : C.Context n) (env : Env.Environment Δ σ) (nt : Canon.Canonical Ψ t) (q : Nat)
  → q < r → Native.WellFormed Γ′ → Meta.Proper Γ nt → Env.Proper Γ′ env → Env.Bounded Γ′ q env
  → Sub.TypedSub Γ Γ′ (Env.values env) → Native.Typ Γ (Meta.read nt) V
  → Evaluated Γ′ Δ (lower Δ σ t) (Raw.replace (Env.values env) (Meta.read nt)) (Laws.replace-code σ t)

record Application (Γ : Native.Context n) (Δ : C.Context n) (r : Nat)
  (run : Maybe (T.Code n)) (source : Native.Term n) (program : I.Code n) : Set where
  constructor applied
  field
    result : Evaluated Γ Δ run source program
    bounded : OldEnv.ValueBound Γ r (Canon.normal (canonical result))

apply-total : {r : Nat} {Γ : Native.Context n} (lower : H.Operation) → Contract r lower
  → (Δ : C.Context n) (a b : Nat) (D : T.Code n) (body : T.Code (suc n)) {f x : T.Code n}
  → (nD : Canon.Canonical Δ D) (nb : Canon.Canonical (Atom.extend Δ a D) body)
  → (nf : Canon.Canonical Δ f) (nx : Canon.Canonical Δ x)
  → Native.WellFormed Γ → Meta.Proper Γ nD → Meta.Proper (Native.extend Γ (Meta.read nD)) nb
  → Meta.Proper Γ nf → Meta.Proper Γ nx
  → Native.Typ Γ (Meta.read nD) (Raw.U a)
  → Native.Typ (Native.extend Γ (Meta.read nD)) (Meta.read nb) (Raw.U b)
  → Native.Typ Γ (Meta.read nf) (Raw.pi (Meta.read nD) (Meta.read nb))
  → Native.Typ Γ (Meta.read nx) (Meta.read nD)
  → OldEnv.ValueBound Γ r (Canon.normal nf)
  → Application Γ Δ r (H.apply lower Δ a b D (C.compile-fixed Δ a D body) f x)
      (Raw.app (Meta.read nf) (Meta.read nx)) (Erase.erase f · Erase.erase x)
apply-total lower contract Δ a b D body nD nb (Canon.universe i) nx wf pD pb pf px hD hb hf hx bound =
  rec (Confluence.sort-not-pi (Inversion.universe-inversion hf))
apply-total lower contract Δ a b D body {f} {x} nD nb (Canon.neutral p) nx wf pD pb pf px hD hb hf hx bound =
  applied (evaluated (T.application a b D (C.compile-fixed Δ a D body) f x)
    (Canon.neutral (Canon.application a b D body nD nb p nx))
    (hD , hb , hf , hx , pD , pb , pf , px)
    (Compute.apply-neutral lower Δ a b D (C.compile-fixed Δ a D body) f x (Canon.neutral-normal p)) Raw.done Eq.refl≈)
    (inl (N.application (Canon.neutral-normal p) (Canon.normal nx)))
apply-total lower contract Δ a b D body nD nb (Canon.product c d A b′ nA nb′) nx wf pD pb pf px hD hb hf hx bound
  with Inversion.pi-inversion hf
... | u , v , hA , hbody , eq = rec (Confluence.sort-not-pi eq)
apply-total lower contract Δ a b D body nD nb (Canon.function c A b′ nA nb′) nx wf pD pb pf px hD hb hf hx (inl p) =
  rec (¬nothing≡just (sym (N.neutral-function p) ∙ Views.function-compile A.classifier-program Δ c A b′))
apply-total {r = r} {Γ = Γ} lower contract Δ a b D body {x = x} nD nb
  nf@(Canon.function c A b′ nA nb′) nx wf pD pb (hA , pA , pb′) px hD hb hf hx (inr (q , le , hq))
  with Rank.application-argument-rank wf hf hx hq | Inversion.lam-inversion hf
... | s , hs , less | u , V , hA₀ , hbody , eq with Confluence.pi-injective eq
... | domain-equal , family-equal = applied answer answer-bound
  where
  argument : Native.Typ Γ (Meta.read nx) (Meta.read nA)
  argument = Native.conversion hx hA (Native.beta-sym domain-equal)
  env = Env.single Δ nx

  recursive : Evaluated Γ Δ (lower Δ (O.single x) b′) (Raw.replace (Env.values env) (Meta.read nb′)) (Laws.replace-code (O.single x) b′)
  recursive = contract Δ env nb′ s (≤-trans less le) wf pb′ (Env.single-proper Δ nx px)
    (Env.single-bound Δ nx s ≤-refl hs) (Env.single-typed Δ nx argument) hbody

  substituted : Raw.replace (Env.values env) (Meta.read nb′) ≡ Raw.substitute (Meta.read nb′) (Meta.read nx)
  substituted = cong (λ σ → Raw.replace σ (Meta.read nb′)) (Env.single-values Δ nx)

  forwards : Raw.Steps (Raw.app (Meta.read nf) (Meta.read nx)) (Meta.read (canonical recursive))
  forwards = Raw.next Raw.beta
    (subst (λ t → Raw.Steps t (Meta.read (canonical recursive))) substituted (reduces recursive))

  answer : Evaluated Γ Δ (H.apply lower Δ a b D (C.compile-fixed Δ a D body) (C.compile-fixed Δ c A b′) x)
    (Raw.app (Meta.read nf) (Meta.read nx)) (Erase.erase (C.compile-fixed Δ c A b′) · Erase.erase x)
  answer = evaluated (output recursive) (canonical recursive) (metadata recursive)
    (Compute.apply-function lower Δ Δ a b c D (C.compile-fixed Δ a D body) A x b′ ∙ computes recursive) forwards
    (Eq.trans≈ (Laws.beta Δ c A b′ x) (equation recursive))

  application-rank = Rank.typing-type-rank wf (Native.application hf hx)
  answer-bound : OldEnv.ValueBound Γ r (Canon.normal (canonical answer))
  answer-bound = inr (fst application-rank ,
    ≤-trans (Rank.application-rank-le-function wf (snd application-rank) hq) le ,
    Rank.type-rank-reduction wf (snd application-rank) forwards)

import CombinatoryMetadataComputationLaws as MC
import CombinatoryFullMeasure as Measure
import NativeAlgebra as Algebra
open import Cubical.Data.Nat.Order using (pred-≤-pred; ¬-<-zero)

private
  below : ∀ {i j fuel} → i < j → j < suc fuel → i < fuel
  below p q = ≤-trans p (pred-≤-pred q)

mutual
  work : (r : Nat) (lower : H.Operation) → Contract r lower → (fuel : Nat)
    → ∀ {m n} {Γ : Native.Context m} {Γ′ : Native.Context n} {Ψ : C.Context m}
      {σ : Fin m → T.Code n} {t : T.Code m} {V : Native.Term m}
    → (Δ : C.Context n) (env : Env.Environment Δ σ) (nt : Canon.Canonical Ψ t)
    → Measure.size t < fuel → Native.WellFormed Γ′
    → Meta.Proper Γ nt → Env.Proper Γ′ env → Env.Bounded Γ′ r env
    → Sub.TypedSub Γ Γ′ (Env.values env) → Native.Typ Γ (Meta.read nt) V
    → Evaluated Γ′ Δ (M.worker lower fuel Δ σ t) (Raw.replace (Env.values env) (Meta.read nt)) (Laws.replace-code σ t)
  work r lower contract zero Δ env nt size wf pt pe bounds hσ ht = rec (¬-<-zero size)
  work r lower contract (suc fuel) Δ env (Canon.universe i) size wf pt pe bounds hσ ht =
    evaluated (T.universe i) (Canon.universe i) pt refl Raw.done Eq.refl≈
  work r lower contract (suc fuel) Δ env (Canon.neutral p) size wf pt pe bounds hσ ht =
    Application.result (neutral-work r lower contract (suc fuel) Δ env p size wf pt pe bounds hσ ht)
  work r lower contract (suc fuel) {Γ = Γ} {Γ′ = Γ′} {Ψ = Ψ} {σ = σ} Δ env
    (Canon.function a D body nD nb) size wf (hD , pD , pb) pe bounds hσ ht with Inversion.lam-inversion ht
  ... | u , V , hD₀ , hbody , eq = answer
    where
    visit = M.worker lower fuel
    domain-result = work r lower contract fuel Δ env nD
      (below (Measure.compile-domain-smaller A.classifier-program Ψ a D body) size) wf pD pe bounds hσ hD
    new-domain = Meta.read (canonical domain-result)
    env′ = Env.lift Δ a (output domain-result) env
    domain-typed = typed wf (Sub.typed-replace hσ hD) domain-result
    hσ′ = Env.lift-typed {Γ = Γ} {Γ′ = Γ′} Δ a (output domain-result) (Meta.read nD) new-domain env hσ
      (Sub.typed-replace hσ hD) (Confluence.steps-beta (reduces domain-result))
    body-result = work r lower contract fuel (Atom.extend Δ a (output domain-result)) env′ nb
      (below (Measure.compile-body-smaller A.classifier-program Ψ a D body) size)
      (Native.wf-extend wf domain-typed) pb (Env.lift-proper Δ a (output domain-result) new-domain env pe)
      (Env.lift-bound Δ a (output domain-result) new-domain env bounds) hσ′ hbody
    lifted = cong (λ ρ → Raw.replace ρ (Meta.read nb)) (Env.lift-values Δ a (output domain-result) env)
    answer : Evaluated Γ′ Δ (M.worker lower (suc fuel) Δ σ (C.compile-fixed Ψ a D body))
      (Raw.replace (Env.values env) (Raw.lam (Meta.read nD) (Meta.read nb)))
      (Laws.replace-code σ (C.compile-fixed Ψ a D body))
    answer = evaluated (C.compile-fixed Δ a (output domain-result) (output body-result))
      (Canon.function a (output domain-result) (output body-result) (canonical domain-result) (canonical body-result))
      (domain-typed , metadata domain-result , metadata body-result)
      (MC.function-step visit lower Δ σ Ψ a D body ∙ Compute.function-result visit Δ σ a D body
        (output domain-result) (output body-result) (computes domain-result) (computes body-result))
      (Raw.steps-lam (reduces domain-result)
        (subst (λ t → Raw.Steps t (Meta.read (canonical body-result))) lifted (reduces body-result)))
      (Laws.function σ Ψ Δ a D body (output domain-result) (output body-result)
        (equation domain-result) (equation body-result))
  work r lower contract (suc fuel) {Γ = Γ} {Γ′ = Γ′} {Ψ = Ψ} {σ = σ} Δ env
    (Canon.product a b D body nD nb) size wf (hD , hb , pD , pb) pe bounds hσ ht = answer
    where
    visit = M.worker lower fuel
    domain-result = work r lower contract fuel Δ env nD
      (below (Measure.product-domain-smaller Ψ a b D body) size) wf pD pe bounds hσ hD
    new-domain = Meta.read (canonical domain-result)
    env′ = Env.lift Δ a (output domain-result) env
    domain-typed = typed wf (Sub.typed-replace hσ hD) domain-result
    hσ′ = Env.lift-typed {Γ = Γ} {Γ′ = Γ′} Δ a (output domain-result) (Meta.read nD) new-domain env hσ
      (Sub.typed-replace hσ hD) (Confluence.steps-beta (reduces domain-result))
    body-result = work r lower contract fuel (Atom.extend Δ a (output domain-result)) env′ nb
      (below (Measure.product-body-smaller Ψ a b D body) size)
      (Native.wf-extend wf domain-typed) pb (Env.lift-proper Δ a (output domain-result) new-domain env pe)
      (Env.lift-bound Δ a (output domain-result) new-domain env bounds) hσ′ hb
    body-typed = typed (Native.wf-extend wf domain-typed) (Sub.typed-replace hσ′ hb) body-result
    lifted = cong (λ ρ → Raw.replace ρ (Meta.read nb)) (Env.lift-values Δ a (output domain-result) env)
    answer : Evaluated Γ′ Δ (M.worker lower (suc fuel) Δ σ (Atom.product Ψ a b D body))
      (Raw.replace (Env.values env) (Raw.pi (Meta.read nD) (Meta.read nb)))
      (Laws.replace-code σ (Atom.product Ψ a b D body))
    answer = evaluated (Atom.product Δ a b (output domain-result) (output body-result))
      (Canon.product a b (output domain-result) (output body-result) (canonical domain-result) (canonical body-result))
      (domain-typed , body-typed , metadata domain-result , metadata body-result)
      (MC.product-step visit lower Δ σ Ψ a b D body ∙ Compute.product-result visit Δ σ a b D body
        (output domain-result) (output body-result) (computes domain-result) (computes body-result))
      (Raw.steps-pi (reduces domain-result)
        (subst (λ t → Raw.Steps t (Meta.read (canonical body-result))) lifted (reduces body-result)))
      (Laws.product σ Ψ Δ a b D body (output domain-result) (output body-result)
        (equation domain-result) (equation body-result))

  neutral-work : (r : Nat) (lower : H.Operation) → Contract r lower → (fuel : Nat)
    → ∀ {m n} {Γ : Native.Context m} {Γ′ : Native.Context n} {Ψ : C.Context m}
      {σ : Fin m → T.Code n} {t : T.Code m} {V : Native.Term m}
    → (Δ : C.Context n) (env : Env.Environment Δ σ) (nt : Canon.Neutral Ψ t)
    → Measure.size t < fuel → Native.WellFormed Γ′
    → Meta.ProperNeutral Γ nt → Env.Proper Γ′ env → Env.Bounded Γ′ r env
    → Sub.TypedSub Γ Γ′ (Env.values env) → Native.Typ Γ (Meta.read (Canon.neutral nt)) V
    → Application Γ′ Δ r (M.worker lower fuel Δ σ t) (Raw.replace (Env.values env) (Meta.read (Canon.neutral nt))) (Laws.replace-code σ t)
  neutral-work r lower contract zero Δ env nt size wf pt pe bounds hσ ht = rec (¬-<-zero size)
  neutral-work r lower contract (suc fuel) {σ = σ} Δ env (Canon.free i) size wf pt pe bounds hσ ht =
    applied (evaluated (σ i) (env i) (pe i) refl Raw.done Eq.refl≈) (bounds i)
  neutral-work r lower contract (suc fuel) {Γ = Γ} {Γ′ = Γ′} {Ψ = Ψ} {σ = σ} Δ env
    nt@(Canon.application a b D body {f} {x} nD nb nf nx) size wf
    (hD , hb , hf , hx , pD , pb , pf , px) pe bounds hσ ht = applied answer (Application.bounded application)
    where
    visit = M.worker lower fuel
    E = C.compile-fixed Ψ a D body
    domain-result = work r lower contract fuel Δ env nD
      (below (Measure.application-domain-smaller a b D E f x) size) wf pD pe bounds hσ hD
    new-domain = Meta.read (canonical domain-result)
    env′ = Env.lift Δ a (output domain-result) env
    domain-typed = typed wf (Sub.typed-replace hσ hD) domain-result
    hσ′ = Env.lift-typed {Γ = Γ} {Γ′ = Γ′} Δ a (output domain-result) (Meta.read nD) new-domain env hσ
      (Sub.typed-replace hσ hD) (Confluence.steps-beta (reduces domain-result))
    body-result = work r lower contract fuel (Atom.extend Δ a (output domain-result)) env′ nb
      (below (Canon.family-body-smaller Ψ a b D body f x) size)
      (Native.wf-extend wf domain-typed) pb (Env.lift-proper Δ a (output domain-result) new-domain env pe)
      (Env.lift-bound Δ a (output domain-result) new-domain env bounds) hσ′ hb
    body-typed = typed (Native.wf-extend wf domain-typed) (Sub.typed-replace hσ′ hb) body-result
    lifted = cong (λ ρ → Raw.replace ρ (Meta.read nb)) (Env.lift-values Δ a (output domain-result) env)
    body-forwards : Raw.Steps (Raw.replace (Raw.liftSubstitution (Env.values env)) (Meta.read nb))
      (Meta.read (canonical body-result))
    body-forwards = subst (λ t → Raw.Steps t (Meta.read (canonical body-result))) lifted (reduces body-result)
    function-result = neutral-work r lower contract fuel Δ env nf
      (below (Measure.application-function-smaller a b D E f x) size) wf pf pe bounds hσ hf
    fr = Application.result function-result
    argument-result = work r lower contract fuel Δ env nx
      (below (Measure.application-argument-smaller a b D E f x) size) wf px pe bounds hσ hx
    function-typed = Native.conversion (typed wf (Sub.typed-replace hσ hf) fr)
      (Native.product domain-typed body-typed)
      (Algebra.beta-pi (Confluence.steps-beta (reduces domain-result)) (Confluence.steps-beta body-forwards))
    argument-typed = Native.conversion (typed wf (Sub.typed-replace hσ hx) argument-result)
      domain-typed (Confluence.steps-beta (reduces domain-result))
    application = apply-total lower contract Δ a b (output domain-result) (output body-result)
      (canonical domain-result) (canonical body-result) (canonical fr) (canonical argument-result) wf
      (metadata domain-result) (metadata body-result) (metadata fr) (metadata argument-result)
      domain-typed body-typed function-typed argument-typed (Application.bounded function-result)
    ar = Application.result application
    answer : Evaluated Γ′ Δ (M.worker lower (suc fuel) Δ σ (T.application a b D E f x))
      (Raw.replace (Env.values env) (Meta.read (Canon.neutral nt)))
      (Laws.replace-code σ (T.application a b D E f x))
    answer = evaluated (output ar) (canonical ar) (metadata ar)
      (MC.neutral-step visit lower Δ σ nt ∙ MC.application-result visit lower Δ σ Ψ a b D body f x
        (output domain-result) (output body-result) (output fr) (output argument-result)
        (computes domain-result) (computes body-result) (computes fr) (computes argument-result) ∙ computes ar)
      (Raw.steps-trans (Raw.steps-app (reduces fr) (reduces argument-result)) (reduces ar))
      (Eq.trans≈ (Eq.application (equation fr) (equation argument-result)) (equation ar))

private
  abort : H.Operation
  abort _ _ _ = nothing

-- The public theorem discharges the smaller-rank contract by recursion on r.
-- It returns canonical whole annotation data and ORIGINAL metadata typing.
total : (r : Nat)
  → ∀ {m n} {Γ : Native.Context m} {Γ′ : Native.Context n} {Ψ : C.Context m}
    {σ : Fin m → T.Code n} {t : T.Code m} {V : Native.Term m}
  → (Δ : C.Context n) (env : Env.Environment Δ σ) (nt : Canon.Canonical Ψ t)
  → Native.WellFormed Γ′ → Meta.Proper Γ nt → Env.Proper Γ′ env → Env.Bounded Γ′ r env
  → Sub.TypedSub Γ Γ′ (Env.values env) → Native.Typ Γ (Meta.read nt) V
  → Evaluated Γ′ Δ (M.hereditary r Δ σ t) (Raw.replace (Env.values env) (Meta.read nt)) (Laws.replace-code σ t)
total zero {t = t} Δ env nt wf pt pe bounds hσ ht =
  work zero abort impossible (suc (Measure.size t)) Δ env nt ≤-refl wf pt pe bounds hσ ht
  where
  impossible : Contract zero abort
  impossible Δ env nt q less wf pt pe bounds hσ ht = rec (¬-<-zero less)
total (suc r) {t = t} Δ env nt wf pt pe bounds hσ ht =
  work (suc r) (M.hereditary r) smaller (suc (Measure.size t)) Δ env nt ≤-refl wf pt pe bounds hσ ht
  where
  smaller : Contract (suc r) (M.hereditary r)
  smaller Δ env nt q less wf pt pe bounds hσ ht =
    total r Δ env nt wf pt pe (Env.bounded-monotone env (pred-≤-pred less) bounds) hσ ht

application-total : {Γ : Native.Context n} (Δ : C.Context n) (a b : Nat)
  (D : T.Code n) (body : T.Code (suc n)) {f x : T.Code n}
  (nD : Canon.Canonical Δ D) (nb : Canon.Canonical (Atom.extend Δ a D) body)
  (nf : Canon.Canonical Δ f) (nx : Canon.Canonical Δ x)
  → Native.WellFormed Γ → Meta.Proper Γ nD → Meta.Proper (Native.extend Γ (Meta.read nD)) nb
  → Meta.Proper Γ nf → Meta.Proper Γ nx
  → Native.Typ Γ (Meta.read nD) (Raw.U a)
  → Native.Typ (Native.extend Γ (Meta.read nD)) (Meta.read nb) (Raw.U b)
  → Native.Typ Γ (Meta.read nf) (Raw.pi (Meta.read nD) (Meta.read nb))
  → Native.Typ Γ (Meta.read nx) (Meta.read nD)
  → Evaluated Γ Δ (H.apply (M.hereditary a) Δ a b D (C.compile-fixed Δ a D body) f x)
      (Raw.app (Meta.read nf) (Meta.read nx)) (Erase.erase f · Erase.erase x)
application-total Δ a b D body nD nb (Canon.universe i) nx wf pD pb pf px hD hb hf hx =
  rec (Confluence.sort-not-pi (Inversion.universe-inversion hf))
application-total Δ a b D body {f} {x} nD nb (Canon.neutral p) nx wf pD pb pf px hD hb hf hx =
  evaluated (T.application a b D (C.compile-fixed Δ a D body) f x)
    (Canon.neutral (Canon.application a b D body nD nb p nx))
    (hD , hb , hf , hx , pD , pb , pf , px)
    (Compute.apply-neutral (M.hereditary a) Δ a b D (C.compile-fixed Δ a D body) f x (Canon.neutral-normal p)) Raw.done Eq.refl≈
application-total Δ a b D body nD nb (Canon.product c d A b′ nA nb′) nx wf pD pb pf px hD hb hf hx
  with Inversion.pi-inversion hf
... | u , v , hA , hbody , eq = rec (Confluence.sort-not-pi eq)
application-total {Γ = Γ} Δ a b D body {x = x} nD nb
  nf@(Canon.function c A b′ nA nb′) nx wf pD pb (hA , pA , pb′) px hD hb hf hx
  with Inversion.lam-inversion hf
... | u , V , hA₀ , hbody , eq with Confluence.pi-injective eq
... | domain-equal , family-equal = answer
  where
  argument : Native.Typ Γ (Meta.read nx) (Meta.read nA)
  argument = Native.conversion hx hA (Native.beta-sym domain-equal)
  env = Env.single Δ nx

  recursive : Evaluated Γ Δ (M.hereditary a Δ (O.single x) b′)
    (Raw.replace (Env.values env) (Meta.read nb′)) (Laws.replace-code (O.single x) b′)
  recursive = total a Δ env nb′ wf pb′ (Env.single-proper Δ nx px)
    (Env.single-bound Δ nx a ≤-refl (Meta.read nD , hx , hD)) (Env.single-typed Δ nx argument) hbody

  substituted : Raw.replace (Env.values env) (Meta.read nb′) ≡ Raw.substitute (Meta.read nb′) (Meta.read nx)
  substituted = cong (λ σ → Raw.replace σ (Meta.read nb′)) (Env.single-values Δ nx)

  forwards : Raw.Steps (Raw.app (Meta.read nf) (Meta.read nx)) (Meta.read (canonical recursive))
  forwards = Raw.next Raw.beta
    (subst (λ t → Raw.Steps t (Meta.read (canonical recursive))) substituted (reduces recursive))

  answer : Evaluated Γ Δ
    (H.apply (M.hereditary a) Δ a b D (C.compile-fixed Δ a D body) (C.compile-fixed Δ c A b′) x)
    (Raw.app (Meta.read nf) (Meta.read nx)) (Erase.erase (C.compile-fixed Δ c A b′) · Erase.erase x)
  answer = evaluated (output recursive) (canonical recursive) (metadata recursive)
    (Compute.apply-function (M.hereditary a) Δ Δ a b c D (C.compile-fixed Δ a D body) A x b′ ∙ computes recursive) forwards
    (Eq.trans≈ (Laws.beta Δ c A b′ x) (equation recursive))
