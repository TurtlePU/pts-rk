{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalAlgebra where

-- Intrinsically typed normal constructors over canonical binder-free DATA.
-- Native Γ and original Typ occur only in certificate indices/fields; the
-- independent executable operations consume source codes and numeric ranks.
-- Certificate-history reconstruction is a separate deterministic layer.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Foundations.Prelude using (subst2; subst-filler)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
import CombinatoryCanonicalMetadata as Canon
import CombinatoryCanonicalMetadataRenaming as Rename
import CombinatoryMetadataTyping as Meta
import CombinatoryMetadataTypingRenaming as MetaRename
import NativeTyping as Native
import NativeSubstitution as Sub
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable n a b r : Nat

record TypeEvidence (Γ : Native.Context n) (Δ : C.Context n) (r : Nat) (code : T.Code n) : Set where
  constructor type-evidence
  field
    canonical : Canon.Canonical Δ code
    proper : Meta.Proper Γ canonical
    sorted : Native.Typ Γ (Meta.read canonical) (Raw.U r)

record Type (Γ : Native.Context n) (Δ : C.Context n) (r : Nat) : Set where
  constructor normal-type
  field
    code : T.Code n
    evidence : TypeEvidence Γ Δ r code

read-type : {Γ : Native.Context n} {Δ : C.Context n} → Type Γ Δ r → Native.Term n
read-type A = Meta.read (TypeEvidence.canonical (Type.evidence A))

record TermEvidence {Γ : Native.Context n} {Δ : C.Context n} (A : Type Γ Δ r) (code : T.Code n) : Set where
  constructor term-evidence
  field
    canonical : Canon.Canonical Δ code
    proper : Meta.Proper Γ canonical
    typed : Native.Typ Γ (Meta.read canonical) (read-type A)

record Term {Γ : Native.Context n} {Δ : C.Context n} (A : Type Γ Δ r) : Set where
  constructor normal-term
  field
    code : T.Code n
    evidence : TermEvidence A code

read-term : {Γ : Native.Context n} {Δ : C.Context n} {A : Type Γ Δ r} → Term A → Native.Term n
read-term t = Meta.read (TermEvidence.canonical (Term.evidence t))

native-extension : {Γ : Native.Context n} {Δ : C.Context n} → Type Γ Δ a → Native.Context (suc n)
native-extension {Γ = Γ} A = Native.extend Γ (read-type A)

code-extension : {Γ : Native.Context n} {Δ : C.Context n} → Type Γ Δ a → C.Context (suc n)
code-extension {a = a} {Δ = Δ} A = Atom.extend Δ a (Type.code A)

universe : {Γ : Native.Context n} {Δ : C.Context n} (i : Nat) → Type Γ Δ zero
universe i = normal-type (T.universe i) (type-evidence (Canon.universe i) tt (Native.universe i))

as-term : {Γ : Native.Context n} {Δ : C.Context n} (A : Type Γ Δ r) → Term (universe {Γ = Γ} {Δ} r)
as-term A = normal-term (Type.code A)
  (term-evidence (TypeEvidence.canonical (Type.evidence A)) (TypeEvidence.proper (Type.evidence A))
    (TypeEvidence.sorted (Type.evidence A)))

product : {Γ : Native.Context n} {Δ : C.Context n}
  (A : Type Γ Δ a) → Type (native-extension A) (code-extension A) b → Type Γ Δ (max (suc a) b)
product {a = a} {b = b} {Δ = Δ} A B = normal-type (Atom.product Δ a b (Type.code A) (Type.code B))
  (type-evidence
    (Canon.product a b (Type.code A) (Type.code B) (TypeEvidence.canonical (Type.evidence A)) (TypeEvidence.canonical (Type.evidence B)))
    (TypeEvidence.sorted (Type.evidence A) , TypeEvidence.sorted (Type.evidence B) ,
      TypeEvidence.proper (Type.evidence A) , TypeEvidence.proper (Type.evidence B))
    (Native.product (TypeEvidence.sorted (Type.evidence A)) (TypeEvidence.sorted (Type.evidence B))))

function : {Γ : Native.Context n} {Δ : C.Context n}
  (A : Type Γ Δ a) {B : Type (native-extension A) (code-extension A) b} → Term B → Term (product A B)
function {a = a} {Δ = Δ} A {B} t = normal-term (C.compile-fixed Δ a (Type.code A) (Term.code t))
  (term-evidence
    (Canon.function a (Type.code A) (Term.code t) (TypeEvidence.canonical (Type.evidence A)) (TermEvidence.canonical (Term.evidence t)))
    (TypeEvidence.sorted (Type.evidence A) , TypeEvidence.proper (Type.evidence A) , TermEvidence.proper (Term.evidence t))
    (Native.abstraction (TypeEvidence.sorted (Type.evidence A)) (TermEvidence.typed (Term.evidence t))))

weaken-type : {Γ : Native.Context n} {Δ : C.Context n}
  (D : Type Γ Δ a) → Type Γ Δ r → Type (native-extension D) (code-extension D) r
weaken-type {a = a} {r = r} {Γ = Γ} {Δ = Δ} D A = normal-type (T.rename fsuc (Type.code A))
  (type-evidence (Rename.weaken Δ a (Type.code D) pA)
    (MetaRename.weaken Δ a (Type.code D) (read-type D) pA (TypeEvidence.proper (Type.evidence A)))
    (subst (λ t → Native.Typ (native-extension D) t (Raw.U r))
      (sym (Rename.weaken-readback Δ a (Type.code D) pA)) (Sub.weakening (TypeEvidence.sorted (Type.evidence A)))))
  where pA = TypeEvidence.canonical (Type.evidence A)

weaken-term : {Γ : Native.Context n} {Δ : C.Context n}
  (D : Type Γ Δ a) {A : Type Γ Δ r} → Term A → Term (weaken-type D A)
weaken-term {a = a} {Δ = Δ} D {A} t = normal-term (T.rename fsuc (Term.code t))
  (term-evidence (Rename.weaken Δ a (Type.code D) pt)
    (MetaRename.weaken Δ a (Type.code D) (read-type D) pt (TermEvidence.proper (Term.evidence t)))
    (subst2 (Native.Typ (native-extension D))
      (sym (Rename.weaken-readback Δ a (Type.code D) pt))
      (sym (Rename.weaken-readback Δ a (Type.code D) (TypeEvidence.canonical (Type.evidence A))))
      (Sub.weakening (TermEvidence.typed (Term.evidence t)))))
  where pt = TermEvidence.canonical (Term.evidence t)

newest : {Γ : Native.Context n} {Δ : C.Context n} (A : Type Γ Δ a) → Term (weaken-type A A)
newest {a = a} {Δ = Δ} A = normal-term (T.var fzero)
  (term-evidence (Canon.neutral (Canon.free fzero)) tt
    (subst (Native.Typ (native-extension A) (Raw.var fzero))
      (sym (Rename.weaken-readback Δ a (Type.code A) (TypeEvidence.canonical (Type.evidence A)))) (Native.lookup-var fzero)))

-- Type-level inhabitants and conversion are genuine original Typ operations;
-- they preserve the literal executable code and all canonical metadata.
as-type : {Γ : Native.Context n} {Δ : C.Context n} (r : Nat) → Term (universe {Γ = Γ} {Δ} r) → Type Γ Δ r
as-type r t = normal-type (Term.code t)
  (type-evidence (TermEvidence.canonical (Term.evidence t)) (TermEvidence.proper (Term.evidence t))
    (TermEvidence.typed (Term.evidence t)))

convert : {Γ : Native.Context n} {Δ : C.Context n} {r s : Nat}
  {A : Type Γ Δ r} (B : Type Γ Δ s) → Native.Beta (read-type A) (read-type B) → Term A → Term B
convert B eq t = normal-term (Term.code t)
  (term-evidence (TermEvidence.canonical (Term.evidence t)) (TermEvidence.proper (Term.evidence t))
    (Native.conversion (TermEvidence.typed (Term.evidence t)) (TypeEvidence.sorted (Type.evidence B)) eq))

import CombinatoryCanonicalOperations as Pure
import CombinatoryPrefixReannotation as Prefix
import CombinatoryMetadataHereditary as Hereditary
import CombinatoryMetadataCorrectness as Correct
import CombinatoryMetadataEnvironments as Environment
import CombinatoryAnnotatedOpening as Opening
import CombinatoryHereditary as H
import NativeConfluence as Confluence
open import Cubical.Data.Nat.Order using (≤-refl)

private
  type-evidence-read : {Γ : Native.Context n} {Δ : C.Context n} {r : Nat} {s t : T.Code n}
    (p : s ≡ t) (e : TypeEvidence Γ Δ r s)
    → Meta.read (TypeEvidence.canonical (subst (TypeEvidence Γ Δ r) p e))
      ≡ Meta.read (TypeEvidence.canonical e)
  type-evidence-read {Γ = Γ} {Δ} {r} p e = sym
    (λ i → Meta.read (TypeEvidence.canonical (subst-filler (TypeEvidence Γ Δ r) p e i)))

module Instantiation {n a b : Nat} {Γ : Native.Context n} {Δ : C.Context n}
  (wf : Native.WellFormed Γ) (A : Type Γ Δ a)
  (B : Type (native-extension A) (code-extension A) b) (x : Term A) where
  private
    nA = TypeEvidence.canonical (Type.evidence A)
    nB = TypeEvidence.canonical (Type.evidence B)
    nx = TermEvidence.canonical (Term.evidence x)
    hA = TypeEvidence.sorted (Type.evidence A)
    hB = TypeEvidence.sorted (Type.evidence B)
    hx = TermEvidence.typed (Term.evidence x)
    env = Environment.single Δ nx
    hσ = Environment.single-typed Δ nx hx

  result : Correct.Evaluated Γ Δ (Hereditary.hereditary a Δ (Opening.single (Term.code x)) (Type.code B))
    (Raw.replace (Environment.values env) (read-type B))
  result = Correct.total a Δ env nB wf (TypeEvidence.proper (Type.evidence B))
    (Environment.single-proper Δ nx (TermEvidence.proper (Term.evidence x)))
    (Environment.single-bound Δ nx a ≤-refl (read-type A , hx , hA)) hσ hB

  private
    result-evidence : TypeEvidence Γ Δ b (Correct.Evaluated.output result)
    result-evidence = type-evidence (Correct.Evaluated.canonical result) (Correct.Evaluated.metadata result)
      (Correct.typed wf (Sub.typed-replace hσ hB) result)
    code-agrees : Pure.instantiate Δ a (Type.code B) (Term.code x) ≡ Correct.Evaluated.output result
    code-agrees = cong (Prefix.extract (T.universe zero)) (Correct.Evaluated.computes result)

  abstract
    evidence : TypeEvidence Γ Δ b (Pure.instantiate Δ a (Type.code B) (Term.code x))
    evidence = subst (TypeEvidence Γ Δ b) (sym code-agrees) result-evidence

  type : Type Γ Δ b
  type = normal-type (Pure.instantiate Δ a (Type.code B) (Term.code x)) evidence

  abstract
    forwards : Raw.Steps (Raw.substitute (read-type B) (read-term x)) (read-type type)
    forwards = subst (Raw.Steps (Raw.substitute (read-type B) (read-term x)))
      (sym (type-evidence-read (sym code-agrees) result-evidence))
      (subst (λ t → Raw.Steps t (Meta.read (Correct.Evaluated.canonical result)))
        (cong (λ σ → Raw.replace σ (read-type B)) (Environment.single-values Δ nx)) (Correct.Evaluated.reduces result))
instantiate : {Γ : Native.Context n} {Δ : C.Context n}
  → Native.WellFormed Γ → (A : Type Γ Δ a)
  → Type (native-extension A) (code-extension A) b → Term A → Type Γ Δ b
instantiate = Instantiation.type

private
  term-evidence-read : {Γ : Native.Context n} {Δ : C.Context n} {r : Nat}
    {A : Type Γ Δ r} {s t : T.Code n} (p : s ≡ t) (e : TermEvidence A s)
    → Meta.read (TermEvidence.canonical (subst (TermEvidence A) p e))
      ≡ Meta.read (TermEvidence.canonical e)
  term-evidence-read {A = A} p e = sym
    (λ i → Meta.read (TermEvidence.canonical (subst-filler (TermEvidence A) p e i)))

module Application {n a b : Nat} {Γ : Native.Context n} {Δ : C.Context n}
  (wf : Native.WellFormed Γ) (A : Type Γ Δ a)
  (B : Type (native-extension A) (code-extension A) b)
  (f : Term (product A B)) (x : Term A) where
  nA = TypeEvidence.canonical (Type.evidence A)
  nB = TypeEvidence.canonical (Type.evidence B)
  nf = TermEvidence.canonical (Term.evidence f)
  nx = TermEvidence.canonical (Term.evidence x)
  hA = TypeEvidence.sorted (Type.evidence A)
  hB = TypeEvidence.sorted (Type.evidence B)
  hf = TermEvidence.typed (Term.evidence f)
  hx = TermEvidence.typed (Term.evidence x)
  result = Correct.application-total Δ a b (Type.code A) (Type.code B) nA nB nf nx wf
    (TypeEvidence.proper (Type.evidence A)) (TypeEvidence.proper (Type.evidence B))
    (TermEvidence.proper (Term.evidence f)) (TermEvidence.proper (Term.evidence x)) hA hB hf hx
  code-agrees : Pure.apply Δ a b (Type.code A) (Type.code B) (Term.code f) (Term.code x) ≡ Correct.Evaluated.output result
  code-agrees = cong (Prefix.extract (T.application a b (Type.code A) (C.compile-fixed Δ a (Type.code A) (Type.code B))
    (Term.code f) (Term.code x))) (Correct.Evaluated.computes result)
  result-evidence : TermEvidence (instantiate wf A B x) (Correct.Evaluated.output result)
  result-evidence = term-evidence (Correct.Evaluated.canonical result) (Correct.Evaluated.metadata result)
    (Native.conversion (Correct.typed wf (Native.application hf hx) result)
      (TypeEvidence.sorted (Type.evidence (instantiate wf A B x)))
      (Confluence.steps-beta (Instantiation.forwards wf A B x)))

  abstract
    evidence : TermEvidence (instantiate wf A B x)
      (Pure.apply Δ a b (Type.code A) (Type.code B) (Term.code f) (Term.code x))
    evidence = subst (TermEvidence (instantiate wf A B x)) (sym code-agrees) result-evidence

  term : Term (instantiate wf A B x)
  term = normal-term (Pure.apply Δ a b (Type.code A) (Type.code B) (Term.code f) (Term.code x)) evidence

  abstract
    forwards : Raw.Steps (Raw.app (read-term f) (read-term x)) (read-term term)
    forwards = subst (Raw.Steps (Raw.app (read-term f) (read-term x)))
      (sym (term-evidence-read (sym code-agrees) result-evidence)) (Correct.Evaluated.reduces result)

application : {Γ : Native.Context n} {Δ : C.Context n}
  → (wf : Native.WellFormed Γ) → (A : Type Γ Δ a)
  → (B : Type (native-extension A) (code-extension A) b)
  → Term (product A B) → (x : Term A) → Term (instantiate wf A B x)
application = Application.term

extension-wellformed : {Γ : Native.Context n} {Δ : C.Context n}
  → Native.WellFormed Γ → (A : Type Γ Δ a) → Native.WellFormed (native-extension A)
extension-wellformed wf A = Native.wf-extend wf (TypeEvidence.sorted (Type.evidence A))

weaken-type-read : {Γ : Native.Context n} {Δ : C.Context n} (D : Type Γ Δ a) (A : Type Γ Δ r)
  → read-type (weaken-type D A) ≡ Raw.shift (read-type A)
weaken-type-read {a = a} {Δ = Δ} D A = Rename.weaken-readback Δ a (Type.code D) (TypeEvidence.canonical (Type.evidence A))

weaken-term-read : {Γ : Native.Context n} {Δ : C.Context n} (D : Type Γ Δ a) {A : Type Γ Δ r} (t : Term A)
  → read-term (weaken-term D t) ≡ Raw.shift (read-term t)
weaken-term-read {a = a} {Δ = Δ} D t = Rename.weaken-readback Δ a (Type.code D) (TermEvidence.canonical (Term.evidence t))

apply-type-family : {Γ : Native.Context n} {Δ : C.Context n}
  (wf : Native.WellFormed Γ) (D : Type Γ Δ a) (b : Nat)
  → Term (product D (universe b)) → Term D → Type Γ Δ b
apply-type-family wf D b f x = as-type b
  (convert (universe b) (Native.beta-sym (Confluence.steps-beta (Instantiation.forwards wf D (universe b) x)))
    (application wf D (universe b) f x))

apply-type-family-forwards : {Γ : Native.Context n} {Δ : C.Context n}
  (wf : Native.WellFormed Γ) (D : Type Γ Δ a) (b : Nat)
  (f : Term (product D (universe b))) (x : Term D)
  → Raw.Steps (Raw.app (read-term f) (read-term x)) (read-type (apply-type-family wf D b f x))
apply-type-family-forwards wf D b f x = Application.forwards wf D (universe b) f x
