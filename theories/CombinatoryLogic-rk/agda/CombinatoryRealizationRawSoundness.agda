{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRealizationRawSoundness where

-- Structural raw-source soundness from an ordinary native interpretation.
-- The interface below describes only interpreted SOURCE VALUES and their
-- primitive computation/typing laws. It contains no raw Realizes soundness,
-- annotation coherence, successful normalization, or target input premise.
-- Its concrete instance must come from the completed source/native fold.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import StrongCombinatory as C
import AnnotatedCombinatorySource as Annotated
import CombinatoryLogical as Logical
import CombinatoryRealizedAlgebra as Realized
import CombinatoryNativeAnnotations as Ann
import CombinatoryNativeAtomTyping as Atoms
import CombinatoryStrongDeduction as AtomTypes
import CombinatoryForwardAnnotationTyping as Forward
import NativeTyping as N
import NativePreservation as Preservation
import NativeAlgebra as Algebra
import BoundedReduction as Raw
private module S = Annotated.CatalogueSource

-- These are guards on the INTERPRETED values, before any raw program is
-- provided. The raw typing of a represented program is derived below.
record ApplicationMeaning {n : Nat} (Γ : N.Context n) (a b : Nat)
  (D E f x out : N.Term n) : Set where
  field
    domain : N.Typ Γ D (Raw.U a)
    family : N.Typ Γ E (Raw.pi D (Raw.U b))
    function : N.Typ Γ f (Raw.pi D (Raw.app (Raw.shift E) (Raw.var fzero)))
    argument : N.Typ Γ x D
    computes : N.Beta (Raw.app f x) out

record Readout : Set where
  field
    context : ∀ {n} → S.Context n → N.Context n
    wellformed : ∀ {n} (Ω : S.Context n) → N.WellFormed (context Ω)
    subject : ∀ {n} (Ω : S.Context n) → C.Tm (S.world Ω) → N.Term n
    sorted : ∀ {n} (Ω : S.Context n) (r : Nat) (D : C.Tm (S.world Ω))
      → C.tyOf D ≡ (zero , C.U r) → N.Typ (context Ω) (subject Ω D) (Raw.U r)
    decoded-typing : ∀ {n} (Ω : S.Context n) (r : Nat) (D t : C.Tm (S.world Ω))
      (pD : C.tyOf D ≡ (zero , C.U r)) → C.tyOf t ≡ (r , C.El r D pD)
      → N.Typ (context Ω) (subject Ω t) (subject Ω D)
    universe : ∀ {n} (Ω : S.Context n) (i : Nat)
      → N.Beta (Raw.U i) (subject Ω (C.univ i))
    atom : ∀ {n} (Ω : S.Context n) (h : Annotated.CatalogueAtom)
      → N.Beta (Ann.expand (S.atom h)) (subject Ω (C.subTm (Annotated.catalogue-closed h) C.eps))
    free : ∀ {n} (Ω : S.Context n) (i : Raw.Fin n)
      → N.Beta (Raw.var i) (subject Ω (S.environment Ω i))
    application : ∀ {n} (Ω : S.Context n) (a b : Nat) (D E f x : C.Tm (S.world Ω))
      (pD : C.tyOf D ≡ (zero , C.U a))
      (pE : C.tyOf E ≡ (suc a , C.Pi (C.El a D pD) (C.U b)))
      (pf : C.tyOf f ≡ (max (suc a) b , C.Pi (C.El a D pD)
        (Logical.productFamily a b (D , pD) (E , pE))))
      (px : C.tyOf x ≡ (a , C.El a D pD))
      → ApplicationMeaning (context Ω) a b (subject Ω D) (subject Ω E) (subject Ω f) (subject Ω x)
          (subject Ω (C.runAp (C.makeAp {f = f} {x = x} (C.El a D pD)
            (Logical.productFamily a b (D , pD) (E , pE)) pf px)))

record Input {n : Nat} (Γ : N.Context n) (t : S.Code n) : Set where
  constructor input
  field
    classifier : N.Term n
    typed : N.Typ Γ (Ann.expand t) classifier
    coherent : Ann.Coherent Γ t

module Interpret (readout : Readout) where
  private module I = Readout readout

  record Result {n : Nat} (Ω : S.Context n) (t : S.Code n) (v : C.Tm (S.world Ω)) : Set where
    constructor result
    field
      checked : Input (I.context Ω) t
      agrees : N.Beta (Ann.expand t) (I.subject Ω v)

  realize : ∀ {n} {Ω : S.Context n} {t : S.Code n} {v : C.Tm (S.world Ω)}
    → S.Realizes Ω t v → Result Ω t v
  realize {Ω = Ω} (S.universe-code i) = result
    (input (Raw.U zero) (N.universe i) (Ann.universe i)) (I.universe Ω i)
  realize {Ω = Ω} (S.atom-code h) = result
    (input (Atoms.expand (AtomTypes.classifier h)) (Atoms.atom-typed (I.context Ω) h) (Ann.atom h))
    (I.atom Ω h)
  realize {Ω = Ω} (S.variable-code i) = result
    (input (N.lookup (I.context Ω) i) (N.lookup-var i) (Ann.free i)) (I.free Ω i)
  realize {Ω = Ω} (S.application-code a b {A = D} {B = E} {f = f} {x = x}
      {A′ = d} {B′ = e} {f′ = f′} {x′ = x′} rd re rf rx pD pE pf px) =
    result (input (Raw.app (Ann.expand E) (Ann.expand x)) Step.result
      (Step.coherent (Input.coherent (Result.checked d′)) (Input.coherent (Result.checked e′))
        (Input.coherent (Result.checked ff)) (Input.coherent (Result.checked xx))))
      (N.beta-trans (Algebra.beta-app (Result.agrees ff) (Result.agrees xx)) Meaning.computes)
    where
    d′ = realize rd
    e′ = realize re
    ff = realize rf
    xx = realize rx
    module Meaning = ApplicationMeaning (I.application Ω a b d e f′ x′ pD pE pf px)
    pd : N.Beta (Input.classifier (Result.checked d′)) (Raw.U a)
    pd = Preservation.type-stability (I.wellformed Ω) (Input.typed (Result.checked d′))
      Meaning.domain (Result.agrees d′)
    pe : N.Beta (Input.classifier (Result.checked e′)) (Raw.pi (Ann.expand D) (Raw.U b))
    pe = N.beta-trans (Preservation.type-stability (I.wellformed Ω) (Input.typed (Result.checked e′))
      Meaning.family (Result.agrees e′)) (Algebra.beta-pi (N.beta-sym (Result.agrees d′)) N.beta-refl)
    pf′ : N.Beta (Input.classifier (Result.checked ff)) (Raw.pi (Ann.expand D) (Ann.opened E))
    pf′ = N.beta-trans (Preservation.type-stability (I.wellformed Ω) (Input.typed (Result.checked ff))
      Meaning.function (Result.agrees ff)) (Algebra.beta-pi (N.beta-sym (Result.agrees d′))
        (Algebra.beta-app (Algebra.beta-rename fsuc (N.beta-sym (Result.agrees e′))) N.beta-refl))
    px′ : N.Beta (Input.classifier (Result.checked xx)) (Ann.expand D)
    px′ = N.beta-trans (Preservation.type-stability (I.wellformed Ω) (Input.typed (Result.checked xx))
      Meaning.argument (Result.agrees xx)) (N.beta-sym (Result.agrees d′))
    module Step = Forward.Application {a = a} {b = b} {Γ = I.context Ω}
      {D = D} {E = E} {f = f} {x = x} (Input.typed (Result.checked d′)) (Input.typed (Result.checked e′))
      (Input.typed (Result.checked ff)) (Input.typed (Result.checked xx)) pd pe pf′ px′

  input-of : ∀ {n} {Ω : S.Context n} {t : S.Code n} {v : C.Tm (S.world Ω)}
    → S.Realizes Ω t v → Input (I.context Ω) t
  input-of p = Result.checked (realize p)

  -- Exact represented classifiers, not just existential raw typability.
  -- Both raw subjects are first typed by the structural theorem above.
  type-original : ∀ {n r} {Ω : S.Context n} {D : S.Code n}
    → Realized.Type Ω r D → N.Typ (I.context Ω) (Ann.expand D) (Raw.U r)
  type-original {r = r} {Ω} A = N.conversion (Input.typed (Result.checked proof)) (N.universe r)
    (Preservation.type-stability (I.wellformed Ω) (Input.typed (Result.checked proof))
      (I.sorted Ω r (Realized.Type.value A) (Realized.Type.sorted A)) (Result.agrees proof))
    where
    proof = realize (Realized.Type.realizes A)

  term-original : ∀ {n r} {Ω : S.Context n} {D t : S.Code n}
    {A : Realized.Type Ω r D} → Realized.Term A t
    → N.Typ (I.context Ω) (Ann.expand t) (Ann.expand D)
  term-original {r = r} {Ω} {A = A} t = N.conversion (Input.typed (Result.checked proof))
    (type-original A) (N.beta-trans
      (Preservation.type-stability (I.wellformed Ω) (Input.typed (Result.checked proof))
        (I.decoded-typing Ω r (Realized.Type.value A) (Realized.Term.value t)
          (Realized.Type.sorted A) (Realized.Term.typed t)) (Result.agrees proof))
      (N.beta-sym (Result.agrees classifier)))
    where
    proof = realize (Realized.Term.realizes t)
    classifier = realize (Realized.Type.realizes A)

  term-input : ∀ {n r} {Ω : S.Context n} {D t : S.Code n}
    {A : Realized.Type Ω r D} → Realized.Term A t → Input (I.context Ω) t
  term-input {D = D} t = input (Ann.expand D) (term-original t)
    (Input.coherent (input-of (Realized.Term.realizes t)))
