{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCheckedOperationSemantics where

-- Original native reading laws for the existing direct checked operations.
-- These proofs do not enter any executable field.
open import PTSPrelude
open import CombinatoryCheckedNormal
import CombinatoryCheckedOperations as Op
import CombinatoryCheckedConversion as Read
import CombinatoryNormalAlgebra as N
import CombinatoryNormalContextOperations as ContextOp
import CombinatoryCanonicalMetadata as Canon
import CombinatoryMetadataWitnesses as Witness
import NativeTyping as Native
import NativeInversion as Inversion
import BoundedReduction as Raw
private variable n a b r : Nat

abstract
  universe : (Γ : Con n) (i : Nat) → Read.read-type (Op.universe Γ i) ≡ Raw.U i
  universe Γ i = Witness.same-read
    (N.TypeEvidence.canonical (type-evidence (Op.universe Γ i))) (Canon.universe {Γ = scope Γ} i) refl

  product : (Γ : Con n) (A : Ty Γ a) (B : Ty (Op.extension Γ A) b)
    → Read.read-type (Op.product Γ A B) ≡ Raw.pi (Read.read-type A) (Read.read-type B)
  product {a = a} {b = b} Γ A B = Witness.same-read
    (N.TypeEvidence.canonical (type-evidence (Op.product Γ A B)))
    (Canon.product a b (Ty.code A) (Ty.code B)
      (N.TypeEvidence.canonical (type-evidence A)) (N.TypeEvidence.canonical (type-evidence B))) refl

  function : (Γ : Con n) (A : Ty Γ a) {B : Ty (Op.extension Γ A) b} (t : Tm B)
    → Read.read-term (Op.function Γ A t) ≡ Raw.lam (Read.read-type A) (Read.read-term t)
  function {a = a} Γ A t = Witness.same-read
    (N.TermEvidence.canonical (term-evidence (Op.function Γ A t)))
    (Canon.function a (Ty.code A) (Tm.code t)
      (N.TypeEvidence.canonical (type-evidence A)) (N.TermEvidence.canonical (term-evidence t))) refl

  as-type : (Γ : Con n) (r : Nat) (t : Tm (Op.universe Γ r))
    → Read.read-type (Op.as-type Γ r t) ≡ Read.read-term t
  as-type Γ r t = Witness.same-read
    (N.TypeEvidence.canonical (type-evidence (Op.as-type Γ r t)))
    (N.TermEvidence.canonical (term-evidence t)) refl

  as-term : (Γ : Con n) (A : Ty Γ r)
    → Read.read-term (Op.as-term Γ A) ≡ Read.read-type A
  as-term Γ A = Witness.same-read
    (N.TermEvidence.canonical (term-evidence (Op.as-term Γ A)))
    (N.TypeEvidence.canonical (type-evidence A)) refl

module Instantiation {n a b : Nat} (Γ : Con n) (A : Ty Γ a) (B : Ty (Op.extension Γ A) b) (x : Tm A) where
  private
    domain = backend-type A
    body = ContextOp.type-at (backend-context Γ) domain (backend-type B)
    old = N.instantiate (wellformed Γ) domain body (backend-term x)
  abstract
    forward : Raw.Steps (Raw.substitute (Read.read-type B) (Read.read-term x))
      (Read.read-type (Op.instantiate Γ A B x))
    forward = subst (Raw.Steps _)
      (Witness.same-read (N.TypeEvidence.canonical (N.Type.evidence old))
        (N.TypeEvidence.canonical (type-evidence (Op.instantiate Γ A B x))) refl)
      (N.Instantiation.forwards (wellformed Γ) domain body (backend-term x))

module Application {n a b : Nat} (Γ : Con n) (A : Ty Γ a) (B : Ty (Op.extension Γ A) b)
  (f : Tm (Op.product Γ A B)) (x : Tm A) where
  private
    domain = backend-type A
    body = ContextOp.type-at (backend-context Γ) domain (backend-type B)
    old-f = N.convert {A = backend-type (Op.product Γ A B)} (N.product domain body)
      (Inversion.beta-path (product Γ A B)) (backend-term f)
    old = N.application (wellformed Γ) domain body old-f (backend-term x)
  abstract
    forward : Raw.Steps (Raw.app (Read.read-term f) (Read.read-term x)) (Read.read-term (Op.application Γ A B f x))
    forward = subst (Raw.Steps _)
      (Witness.same-read (N.TermEvidence.canonical (N.Term.evidence old))
        (N.TermEvidence.canonical (term-evidence (Op.application Γ A B f x))) refl)
      (N.Application.forwards (wellformed Γ) domain body old-f (backend-term x))
