{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryHereditaryCorrectness where

-- Correctness induction for the implemented source evaluator. A Contract is
-- strictly a smaller-rank induction hypothesis; it does not assert the current
-- rank case. Every native judgment below is the original annotated Typ.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Data.Maybe using (Maybe; just; nothing)
open import Cubical.Data.Maybe.Properties using (¬nothing≡just)
open import Cubical.Data.Empty using (rec)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-refl; ≤-trans)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryAnnotatedOpening as O
import CombinatoryCanonicalInputs as N
import CombinatoryCanonicalReadback as Read
import CombinatoryHereditary as H
import CombinatoryHereditaryComputation as Compute
import CombinatoryHereditaryViews as Views
import CombinatoryHereditaryEnvironments as Env
import BoundedReduction as Raw
import NativeTyping as Native
import NativeRanks as Rank
import NativeInversion as Inversion
import NativeSubstitution as Sub
import NativeConfluence as Confluence
import NativePreservation as Preservation
private module T = A.Syntax A.CatalogueAtom
private variable m n : Nat

record Evaluated (run : Maybe (T.Code n)) (source : Native.Term n) : Set where
  constructor evaluated
  field
    output : T.Code n
    normal : N.Normal output
    computes : run ≡ just output
    reduces : Raw.Steps source (Read.read normal)
open Evaluated

typed : {Γ : Native.Context n} {run : Maybe (T.Code n)} {source V : Native.Term n}
  → Native.WellFormed Γ → Native.Typ Γ source V → (result : Evaluated run source)
  → Native.Typ Γ (Read.read (normal result)) V
typed wf ht result = Preservation.subject-reductions wf ht (reduces result)

Contract : Nat → H.Operation → Set
Contract r lower = ∀ {m n} {Γ : Native.Context n} {σ : Fin m → T.Code n}
  {t : T.Code m} {V : Native.Term n}
  (Δ : C.Context n) (env : Env.Environment σ) (nt : N.Normal t) (q : Nat)
  → q < r → Native.WellFormed Γ → Env.Bounded Γ q env
  → Native.Typ Γ (Raw.replace (Env.values env) (Read.read nt)) V
  → Evaluated (lower Δ σ t) (Raw.replace (Env.values env) (Read.read nt))

record Application (Γ : Native.Context n) (r : Nat)
  (run : Maybe (T.Code n)) (source : Native.Term n) : Set where
  constructor applied
  field
    result : Evaluated run source
    bounded : Env.ValueBound Γ r (normal result)

apply-total : {r : Nat} {Γ : Native.Context n} (lower : H.Operation) → Contract r lower
  → (Δ : C.Context n) (a b : Nat) (D E : T.Code n) {f x : T.Code n}
  → (nf : N.Normal f) (nx : N.Normal x) {A : Native.Term n} {B : Native.Term (suc n)}
  → Native.WellFormed Γ → Native.Typ Γ (Read.read nf) (Raw.pi A B)
  → Native.Typ Γ (Read.read nx) A → Env.ValueBound Γ r nf
  → Application Γ r (H.apply lower Δ a b D E f x) (Raw.app (Read.read nf) (Read.read nx))
apply-total lower contract Δ a b D E (N.universe i) nx wf hf hx bound =
  rec (Confluence.sort-not-pi (Inversion.universe-inversion hf))
apply-total lower contract Δ a b D E {f} {x} (N.neutral p) nx wf hf hx bound =
  applied (evaluated (T.application a b D E f x) (N.neutral (N.application p nx))
    (Compute.apply-neutral lower Δ a b D E f x p) Raw.done) (inl (N.application p nx))
apply-total lower contract Δ a b D E (N.product Ψ c d A body nA nb) nx wf hf hx bound
  with Inversion.pi-inversion hf
... | u , v , hA , hb , eq = rec (Confluence.sort-not-pi eq)
apply-total lower contract Δ a b D E (N.function Ψ c A body nA nb) nx wf hf hx (inl p) =
  rec (¬nothing≡just (sym (N.neutral-function p) ∙ Views.function-compile A.classifier-program Ψ c A body))
apply-total {r = r} {Γ = Γ} lower contract Δ a b D E {x = x}
  nf@(N.function Ψ c A body nA nb) nx wf hf hx (inr (q , le , hq))
  with Rank.application-argument-rank wf hf hx hq | Inversion.lam-inversion hf
... | s , hs , less | u , V , hA , hb , eq with Confluence.pi-injective eq
... | domain-equal , family-equal = applied answer answer-bound
  where
  argument : Native.Typ Γ (Read.read nx) (Read.read nA)
  argument = Native.conversion hx hA (Native.beta-sym domain-equal)

  env = Env.single nx

  substituted : Raw.replace (Env.values env) (Read.read nb) ≡ Raw.substitute (Read.read nb) (Read.read nx)
  substituted = cong (λ σ → Raw.replace σ (Read.read nb)) (funExt (Env.single-values nx))

  body-typed : Native.Typ Γ (Raw.replace (Env.values env) (Read.read nb)) (Raw.substitute V (Read.read nx))
  body-typed = subst (λ t → Native.Typ Γ t (Raw.substitute V (Read.read nx)))
    (sym substituted) (Sub.substitution hb argument)

  recursive : Evaluated (lower Δ (O.single x) body) (Raw.replace (Env.values env) (Read.read nb))
  recursive = contract Δ env nb s (≤-trans less le) wf
    (Env.single-bound nx s ≤-refl hs) body-typed

  forwards : Raw.Steps (Raw.app (Read.read nf) (Read.read nx)) (Read.read (normal recursive))
  forwards = Raw.next Raw.beta
    (subst (λ t → Raw.Steps t (Read.read (normal recursive))) substituted (reduces recursive))

  answer : Evaluated (H.apply lower Δ a b D E (C.compile-fixed Ψ c A body) x)
    (Raw.app (Read.read nf) (Read.read nx))
  answer = evaluated (output recursive) (normal recursive)
    (Compute.apply-function lower Δ Ψ a b c D E A x body ∙ computes recursive) forwards

  application-rank = Rank.typing-type-rank wf (Native.application hf hx)

  answer-bound : Env.ValueBound Γ r (normal answer)
  answer-bound = inr (fst application-rank ,
    ≤-trans (Rank.application-rank-le-function wf (snd application-rank) hq) le ,
    Rank.type-rank-reduction wf (snd application-rank) forwards)

open import Cubical.Data.Nat.Order using (pred-≤-pred; ¬-<-zero)
import CombinatoryCanonicalAtoms as Atom
import CombinatoryAnnotatedBracketProofs as Bracket

private
  below : ∀ {i j fuel} → i < j → j < suc fuel → i < fuel
  below p q = ≤-trans p (pred-≤-pred q)

mutual
  work : (r : Nat) (lower : H.Operation) → Contract r lower → (fuel : Nat)
    → ∀ {m n} {Γ : Native.Context n} {σ : Fin m → T.Code n} {t : T.Code m} {V : Native.Term n}
    → (Δ : C.Context n) (env : Env.Environment σ) (nt : N.Normal t)
    → H.weight t < fuel → Native.WellFormed Γ → Env.Bounded Γ r env
    → Native.Typ Γ (Raw.replace (Env.values env) (Read.read nt)) V
    → Evaluated (H.worker lower fuel Δ σ t) (Raw.replace (Env.values env) (Read.read nt))
  work r lower contract zero Δ env nt size wf bounds ht = rec (¬-<-zero size)
  work r lower contract (suc fuel) Δ env (N.universe i) size wf bounds ht =
    evaluated (T.universe i) (N.universe i) refl Raw.done
  work r lower contract (suc fuel) Δ env (N.neutral nt) size wf bounds ht =
    Application.result (neutral-work r lower contract (suc fuel) Δ env nt size wf bounds ht)
  work r lower contract (suc fuel) {Γ = Γ} {σ = σ} Δ env
    (N.function Ψ a D body nD nb) size wf bounds ht with Inversion.lam-inversion ht
  ... | u , V , hD , hb , eq = answer
    where
    visit = H.worker lower fuel
    image = Bracket.compiles-to-image A.classifier-program Ψ a D body

    domain-result = work r lower contract fuel Δ env nD
      (below (N.function-domain-smaller {D = D} {f = C.compile-fixed Ψ a D body} {body = body} image) size) wf bounds hD
    new-domain = Read.read (normal domain-result)
    Γ′ = Native.extend Γ new-domain
    env′ = Env.lift env

    lifted : Raw.replace (Env.values env′) (Read.read nb)
      ≡ Raw.replace (Raw.liftSubstitution (Env.values env)) (Read.read nb)
    lifted = cong (λ ρ → Raw.replace ρ (Read.read nb)) (funExt (Env.lift-values env))

    body-typed : Native.Typ Γ′ (Raw.replace (Env.values env′) (Read.read nb)) V
    body-typed = subst (λ t → Native.Typ Γ′ t V) (sym lifted)
      (Preservation.context-last-change hD (Confluence.steps-beta (reduces domain-result)) hb)

    body-result = work r lower contract fuel (Atom.extend Δ a (output domain-result)) env′ nb
      (below (N.function-body-smaller {D = D} {f = C.compile-fixed Ψ a D body} {body = body} image) size)
      (Native.wf-extend wf (typed wf hD domain-result)) (Env.lift-bound new-domain env bounds) body-typed

    answer : Evaluated (H.worker lower (suc fuel) Δ σ (C.compile-fixed Ψ a D body))
      (Raw.replace (Env.values env) (Raw.lam (Read.read nD) (Read.read nb)))
    answer = evaluated (C.compile-fixed Δ a (output domain-result) (output body-result))
      (N.function Δ a (output domain-result) (output body-result) (normal domain-result) (normal body-result))
      (Compute.function-step visit lower Δ σ Ψ a D body
        ∙ Compute.function-result visit Δ σ a D body (output domain-result) (output body-result)
          (computes domain-result) (computes body-result))
      (Raw.steps-lam (reduces domain-result)
        (subst (λ t → Raw.Steps t (Read.read (normal body-result))) lifted (reduces body-result)))
  work r lower contract (suc fuel) {Γ = Γ} {σ = σ} Δ env
    (N.product Ψ a b D body nD nb) size wf bounds ht with Inversion.pi-inversion ht
  ... | u , v , hD , hb , eq = answer
    where
    visit = H.worker lower fuel
    image = Bracket.compiles-to-image A.classifier-program Ψ a D body

    domain-result = work r lower contract fuel Δ env nD
      (below (N.product-domain-smaller a b {D = D} {F = C.compile-fixed Ψ a D body}
        {t = Atom.product Ψ a b D body} refl) size) wf bounds hD
    new-domain = Read.read (normal domain-result)
    Γ′ = Native.extend Γ new-domain
    env′ = Env.lift env

    lifted : Raw.replace (Env.values env′) (Read.read nb)
      ≡ Raw.replace (Raw.liftSubstitution (Env.values env)) (Read.read nb)
    lifted = cong (λ ρ → Raw.replace ρ (Read.read nb)) (funExt (Env.lift-values env))

    body-typed : Native.Typ Γ′ (Raw.replace (Env.values env′) (Read.read nb)) (Raw.U v)
    body-typed = subst (λ t → Native.Typ Γ′ t (Raw.U v)) (sym lifted)
      (Preservation.context-last-change hD (Confluence.steps-beta (reduces domain-result)) hb)

    body-result = work r lower contract fuel (Atom.extend Δ a (output domain-result)) env′ nb
      (below (N.product-body-smaller a b {D = D} {F = C.compile-fixed Ψ a D body}
        {t = Atom.product Ψ a b D body} refl image) size)
      (Native.wf-extend wf (typed wf hD domain-result)) (Env.lift-bound new-domain env bounds) body-typed

    answer : Evaluated (H.worker lower (suc fuel) Δ σ (Atom.product Ψ a b D body))
      (Raw.replace (Env.values env) (Raw.pi (Read.read nD) (Read.read nb)))
    answer = evaluated (Atom.product Δ a b (output domain-result) (output body-result))
      (N.product Δ a b (output domain-result) (output body-result) (normal domain-result) (normal body-result))
      (Compute.product-step visit lower Δ σ Ψ a b D body
        ∙ Compute.product-result visit Δ σ a b D body (output domain-result) (output body-result)
          (computes domain-result) (computes body-result))
      (Raw.steps-pi (reduces domain-result)
        (subst (λ t → Raw.Steps t (Read.read (normal body-result))) lifted (reduces body-result)))

  neutral-work : (r : Nat) (lower : H.Operation) → Contract r lower → (fuel : Nat)
    → ∀ {m n} {Γ : Native.Context n} {σ : Fin m → T.Code n} {t : T.Code m} {V : Native.Term n}
    → (Δ : C.Context n) (env : Env.Environment σ) (nt : N.Neutral t)
    → H.weight t < fuel → Native.WellFormed Γ → Env.Bounded Γ r env
    → Native.Typ Γ (Raw.replace (Env.values env) (Read.read (N.neutral nt))) V
    → Application Γ r (H.worker lower fuel Δ σ t) (Raw.replace (Env.values env) (Read.read (N.neutral nt)))
  neutral-work r lower contract zero Δ env nt size wf bounds ht = rec (¬-<-zero size)
  neutral-work r lower contract (suc fuel) {σ = σ} Δ env (N.free i) size wf bounds ht =
    applied (evaluated (σ i) (env i) refl Raw.done) (bounds i)
  neutral-work r lower contract (suc fuel) {Γ = Γ} {σ = σ} Δ env
    nt@(N.application {a = a} {b = b} {D = D} {E = E} {f = f} {x = x} nf nx) size wf bounds ht
    with Inversion.app-inversion ht
  ... | Domain , Family , hf , hx , eq = applied answer (Application.bounded application)
    where
    visit = H.worker lower fuel
    function-result = neutral-work r lower contract fuel Δ env nf
      (below (N.application-left-smaller a b D E f x) size) wf bounds hf
    fr = Application.result function-result
    argument-result = work r lower contract fuel Δ env nx
      (below (N.application-right-smaller a b D E f x) size) wf bounds hx
    application = apply-total lower contract Δ a b (O.replace σ D) (O.replace σ E)
      (normal fr) (normal argument-result) wf (typed wf hf fr) (typed wf hx argument-result)
      (Application.bounded function-result)
    applied-result = Application.result application

    answer : Evaluated (H.worker lower (suc fuel) Δ σ (T.application a b D E f x))
      (Raw.replace (Env.values env) (Read.read (N.neutral nt)))
    answer = evaluated (output applied-result) (normal applied-result)
      (Compute.neutral-step visit lower Δ σ nt
        ∙ Compute.application-result visit lower Δ σ a b D E f x (output fr) (output argument-result)
          (computes fr) (computes argument-result)
        ∙ computes applied-result)
      (Raw.steps-trans (Raw.steps-app (reduces fr) (reduces argument-result)) (reduces applied-result))

private
  abort : H.Operation
  abort _ _ _ = nothing

-- The smaller-rank contract above is discharged here by ordinary recursion
-- on the explicit rank budget. There is no normalization premise.
total : (r : Nat)
  → ∀ {m n} {Γ : Native.Context n} {σ : Fin m → T.Code n} {t : T.Code m} {V : Native.Term n}
  → (Δ : C.Context n) (env : Env.Environment σ) (nt : N.Normal t)
  → Native.WellFormed Γ → Env.Bounded Γ r env
  → Native.Typ Γ (Raw.replace (Env.values env) (Read.read nt)) V
  → Evaluated (H.hereditary r Δ σ t) (Raw.replace (Env.values env) (Read.read nt))
total zero {t = t} Δ env nt wf bounds ht =
  work zero abort impossible (suc (H.weight t)) Δ env nt ≤-refl wf bounds ht
  where
  impossible : Contract zero abort
  impossible Δ env nt q less wf bounds ht = rec (¬-<-zero less)
total (suc r) {t = t} Δ env nt wf bounds ht =
  work (suc r) (H.hereditary r) smaller (suc (H.weight t)) Δ env nt ≤-refl wf bounds ht
  where
  smaller : Contract (suc r) (H.hereditary r)
  smaller Δ env nt q less wf bounds ht =
    total r Δ env nt wf (Env.bounded-monotone {env = env} (pred-≤-pred less) bounds) ht

-- A single canonical application needs the argument's actual type rank. The
-- function's result may have the same rank as the function itself; no decrease
-- on that result is assumed.
application-total : {Γ : Native.Context n} (r : Nat)
  → (Δ : C.Context n) (a b : Nat) (D E : T.Code n) {f x : T.Code n}
  → (nf : N.Normal f) (nx : N.Normal x) {A : Native.Term n} {B : Native.Term (suc n)}
  → Native.WellFormed Γ → Native.Typ Γ (Read.read nf) (Raw.pi A B)
  → Native.Typ Γ (Read.read nx) A → Rank.TypeRank Γ (Read.read nx) r
  → Evaluated (H.apply (H.hereditary r) Δ a b D E f x) (Raw.app (Read.read nf) (Read.read nx))
application-total r Δ a b D E (N.universe i) nx wf hf hx hr =
  rec (Confluence.sort-not-pi (Inversion.universe-inversion hf))
application-total r Δ a b D E {f} {x} (N.neutral p) nx wf hf hx hr =
  evaluated (T.application a b D E f x) (N.neutral (N.application p nx))
    (Compute.apply-neutral (H.hereditary r) Δ a b D E f x p) Raw.done
application-total r Δ a b D E (N.product Ψ c d A body nA nb) nx wf hf hx hr
  with Inversion.pi-inversion hf
... | u , v , hA , hb , eq = rec (Confluence.sort-not-pi eq)
application-total {Γ = Γ} r Δ a b D E {x = x}
  nf@(N.function Ψ c A body nA nb) nx wf hf hx hr with Inversion.lam-inversion hf
... | u , V , hA , hb , eq with Confluence.pi-injective eq
... | domain-equal , family-equal = answer
  where
  argument : Native.Typ Γ (Read.read nx) (Read.read nA)
  argument = Native.conversion hx hA (Native.beta-sym domain-equal)

  env = Env.single nx

  substituted : Raw.replace (Env.values env) (Read.read nb) ≡ Raw.substitute (Read.read nb) (Read.read nx)
  substituted = cong (λ σ → Raw.replace σ (Read.read nb)) (funExt (Env.single-values nx))

  body-typed : Native.Typ Γ (Raw.replace (Env.values env) (Read.read nb)) (Raw.substitute V (Read.read nx))
  body-typed = subst (λ t → Native.Typ Γ t (Raw.substitute V (Read.read nx)))
    (sym substituted) (Sub.substitution hb argument)

  recursive : Evaluated (H.hereditary r Δ (O.single x) body) (Raw.replace (Env.values env) (Read.read nb))
  recursive = total r Δ env nb wf (Env.single-bound nx r ≤-refl hr) body-typed

  forwards : Raw.Steps (Raw.app (Read.read nf) (Read.read nx)) (Read.read (normal recursive))
  forwards = Raw.next Raw.beta
    (subst (λ t → Raw.Steps t (Read.read (normal recursive))) substituted (reduces recursive))

  answer : Evaluated (H.apply (H.hereditary r) Δ a b D E (C.compile-fixed Ψ c A body) x)
    (Raw.app (Read.read nf) (Read.read nx))
  answer = evaluated (output recursive) (normal recursive)
    (Compute.apply-function (H.hereditary r) Δ Ψ a b c D E A x body ∙ computes recursive) forwards
