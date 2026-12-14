{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryInferredApplication where

-- Original native typing for the concrete inferred application operation.
-- Both recursive computations are the proved total hereditary function. The
-- represented product supplies genuine domain/codomain sort judgments; no
-- typing is inferred backwards from an expansion's beta reduction.
open import PTSPrelude
open import Cubical.Data.Maybe using (Maybe; just)
open import Cubical.Data.Nat.Order using (≤-refl)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
import CombinatoryCanonicalInputs as N
import CombinatoryCanonicalReadback as Read
import CombinatoryAnnotatedOpening as Opening
import CombinatoryPrefixReannotation as P
import CombinatoryInferredResult as Infer
import CombinatoryHereditary as H
import CombinatoryHereditaryViews as Views
import CombinatoryHereditaryEnvironments as Env
import CombinatoryHereditaryCorrectness as Correct
import NativeTyping as Native
import NativeSubstitution as Sub
import NativeConfluence as Confluence
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat
open Infer.Inferred
open Correct.Evaluated

record Checked (Γ : Native.Context n) (p : Infer.Inferred n) : Set where
  constructor checked
  field
    term-normal : N.Normal (term p)
    type-normal : N.Normal (type p)
    term-typed : Native.Typ Γ (Read.read term-normal) (Read.read type-normal)
    type-sorted : Native.Typ Γ (Read.read type-normal) (Raw.U (rank p))
open Checked

record Applied (Γ : Native.Context n) (run : Maybe (Infer.Inferred n))
  (subject classifier : Native.Term n) : Set where
  constructor applied
  field
    result : Infer.Inferred n
    computes : run ≡ just result
    correct : Checked Γ result
    subject-reduces : Raw.Steps subject (Read.read (term-normal correct))
    classifier-reduces : Raw.Steps classifier (Read.read (type-normal correct))

private
  application-computes : (Δ Ψ : C.Context n) (a b : Nat) (D : T.Code n)
    (body : T.Code (suc n)) (f x t′ T′ : T.Code n)
    → H.apply (H.hereditary a) Δ a b D (C.compile-fixed Δ a D body) f x ≡ just t′
    → H.hereditary a Δ (Opening.single x) body ≡ just T′
    → Infer.application Δ
      (Infer.inferred f (Atom.product Ψ a b D body) (max (suc a) b))
      (Infer.inferred x D a) ≡ just (Infer.inferred t′ T′ b)
  application-computes Δ Ψ a b D body f x t′ T′ te Te =
    cong (λ view → P.choose view (Infer.apply-view Δ F X)) (Views.product-product Ψ a b D body)
    ∙ cong (λ value → P.choose value (λ t′ → P.choose (H.hereditary a Δ (Opening.single x) body)
      (λ T′ → just (Infer.inferred t′ T′ b)))) te
    ∙ cong (λ value → P.choose value (λ T′ → just (Infer.inferred t′ T′ b))) Te
    where
    F = Infer.inferred f (Atom.product Ψ a b D body) (max (suc a) b)
    X = Infer.inferred x D a

application-total : {Γ : Native.Context n} (Δ Ψ : C.Context n) (a b : Nat)
  (D : T.Code n) (body : T.Code (suc n)) {f x : T.Code n}
  (nD : N.Normal D) (nb : N.Normal body) (nf : N.Normal f) (nx : N.Normal x)
  → Native.WellFormed Γ
  → Native.Typ Γ (Read.read nD) (Raw.U a)
  → Native.Typ (Native.extend Γ (Read.read nD)) (Read.read nb) (Raw.U b)
  → Native.Typ Γ (Read.read nf) (Raw.pi (Read.read nD) (Read.read nb))
  → Native.Typ Γ (Read.read nx) (Read.read nD)
  → Applied Γ
    (Infer.application Δ (Infer.inferred f (Atom.product Ψ a b D body) (max (suc a) b))
      (Infer.inferred x D a))
    (Raw.app (Read.read nf) (Read.read nx)) (Raw.substitute (Read.read nb) (Read.read nx))
application-total {Γ = Γ} Δ Ψ a b D body {f} {x} nD nb nf nx wf hD hb hf hx =
  applied answer computed certificate (reduces term-result) type-forwards
  where
  env = Env.single nx
  substituted : Raw.replace (Env.values env) (Read.read nb) ≡ Raw.substitute (Read.read nb) (Read.read nx)
  substituted = cong (λ σ → Raw.replace σ (Read.read nb)) (funExt (Env.single-values nx))

  body-typed : Native.Typ Γ (Raw.replace (Env.values env) (Read.read nb)) (Raw.U b)
  body-typed = subst (λ t → Native.Typ Γ t (Raw.U b)) (sym substituted) (Sub.substitution hb hx)

  type-result : Correct.Evaluated (H.hereditary a Δ (Opening.single x) body)
    (Raw.replace (Env.values env) (Read.read nb))
  type-result = Correct.total a Δ env nb wf (Env.single-bound nx a ≤-refl (Read.read nD , hx , hD)) body-typed

  term-result : Correct.Evaluated
    (H.apply (H.hereditary a) Δ a b D (C.compile-fixed Δ a D body) f x)
    (Raw.app (Read.read nf) (Read.read nx))
  term-result = Correct.application-total a Δ a b D (C.compile-fixed Δ a D body)
    nf nx wf hf hx (Read.read nD , hx , hD)

  type-forwards : Raw.Steps (Raw.substitute (Read.read nb) (Read.read nx)) (Read.read (normal type-result))
  type-forwards = subst (λ t → Raw.Steps t (Read.read (normal type-result))) substituted (reduces type-result)

  answer = Infer.inferred (output term-result) (output type-result) b

  computed : Infer.application Δ
    (Infer.inferred f (Atom.product Ψ a b D body) (max (suc a) b))
    (Infer.inferred x D a) ≡ just answer
  computed = application-computes Δ Ψ a b D body f x (output term-result) (output type-result)
    (computes term-result) (computes type-result)

  certificate : Checked Γ answer
  certificate = checked (normal term-result) (normal type-result)
    (Native.conversion (Correct.typed wf (Native.application hf hx) term-result)
      (Correct.typed wf body-typed type-result) (Confluence.steps-beta type-forwards))
    (Correct.typed wf body-typed type-result)

universe-checked : {Γ : Native.Context n} (i : Nat) → Checked Γ (Infer.universe i)
universe-checked i = checked (N.universe i) (N.universe zero) (Native.universe i) (Native.universe zero)

function-checked : {Γ : Native.Context n} (Δ : C.Context n) (a : Nat) (D : T.Code n)
  (nD : N.Normal D) (body : Infer.Inferred (suc n))
  → Native.Typ Γ (Read.read nD) (Raw.U a)
  → Checked (Native.extend Γ (Read.read nD)) body
  → Checked Γ (Infer.function Δ a D body)
function-checked Δ a D nD body hD cb = checked
  (N.function Δ a D (term body) nD (term-normal cb))
  (N.product Δ a (rank body) D (type body) nD (type-normal cb))
  (Native.abstraction hD (term-typed cb)) (Native.product hD (type-sorted cb))

product-checked : {Γ : Native.Context n} (Δ : C.Context n) (a b : Nat)
  (D : T.Code n) (body : T.Code (suc n)) (nD : N.Normal D) (nb : N.Normal body)
  → Native.Typ Γ (Read.read nD) (Raw.U a)
  → Native.Typ (Native.extend Γ (Read.read nD)) (Read.read nb) (Raw.U b)
  → Checked Γ (Infer.product Δ a b D body)
product-checked Δ a b D body nD nb hD hb = checked (N.product Δ a b D body nD nb)
  (N.universe (max (suc a) b)) (Native.product hD hb) (Native.universe (max (suc a) b))
