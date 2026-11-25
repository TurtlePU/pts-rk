{-# OPTIONS --cubical --safe --guardedness #-}
module DependentImageReconstruction where

-- Concrete function/product reconstruction from an annotated normal body.
-- This calls the total source bracket compiler; no abstraction operation is
-- supplied as a hypothesis. Original typing and recursive output annotation
-- still require the compiler's separate source-certificate construction.
open import PTSPrelude
import BoundedReduction as Raw
import NativeTyping as Native
import AnnotatedCombinatorySource as Source
import CombinatoryBracketCompiler as Bracket
import DependentCombinatoryMachine as Machine
open import DependentBracketImages
open import DependentStrongImages
open import DependentNeutralSubstitution using (apply-neutral)

private
  variable n : Nat

function-code : Bracket.ClassifierPrograms → Source.CatalogueSource.Context n
  → Nat → Code n → Source.CatalogueSource.Code (suc n) → Code n
function-code = Bracket.compile

function-image : (cls : Bracket.ClassifierPrograms) (Γ : Source.CatalogueSource.Context n)
  (a : Nat) (A : Code n) (b : Source.CatalogueSource.Code (suc n))
  → Image A (function-code cls Γ a A b) (Bracket.erase b)
function-image = Bracket.compiles-to-image

function-strong : (cls : Bracket.ClassifierPrograms) (Γ : Source.CatalogueSource.Context n)
  (a : Nat) {A : Code n} {b : Source.CatalogueSource.Code (suc n)}
  → Strong A → Strong (Bracket.erase b) → Strong (function-code cls Γ a A b)
function-strong cls Γ a {A} {b} nA nb = function (function-image cls Γ a A b) nA nb

function-sound : (cls : Bracket.ClassifierPrograms) (Γ : Source.CatalogueSource.Context n)
  (a : Nat) {A : Code n} {b : Source.CatalogueSource.Code (suc n)}
  (nA : Strong A) (nb : Strong (Bracket.erase b))
  → Raw.Steps (expand (function-code cls Γ a A b)) (Raw.lam (readback nA) (readback nb))
function-sound cls Γ a {A} {b} nA nb = readback-sound (function-strong cls Γ a {A} {b} nA nb)

product-code : Bracket.ClassifierPrograms → Source.CatalogueSource.Context n
  → Nat → Nat → Code n → Source.CatalogueSource.Code (suc n) → Code n
product-code cls Γ a r A b = atom (Machine.p a r) · A · function-code cls Γ a A b

product-strong : (cls : Bracket.ClassifierPrograms) (Γ : Source.CatalogueSource.Context n)
  (a r : Nat) {A : Code n} {b : Source.CatalogueSource.Code (suc n)}
  → Strong A → Strong (Bracket.erase b) → Strong (product-code cls Γ a r A b)
product-strong cls Γ a r {A} {b} nA nb = product a r (function-image cls Γ a A b) nA nb

product-sound : (cls : Bracket.ClassifierPrograms) (Γ : Source.CatalogueSource.Context n)
  (a r : Nat) {A : Code n} {b : Source.CatalogueSource.Code (suc n)}
  (nA : Strong A) (nb : Strong (Bracket.erase b))
  → Raw.Steps (expand (product-code cls Γ a r A b)) (Raw.pi (readback nA) (readback nb))
product-sound cls Γ a r {A} {b} nA nb = readback-sound (product-strong cls Γ a r {A} {b} nA nb)

-- A constructed function can immediately take a neutral argument using
-- the total code-driven hereditary branch, with no native normalization.
function-apply-neutral : (cls : Bracket.ClassifierPrograms) (Γ : Source.CatalogueSource.Context n)
  (a : Nat) {A x : Code n} {b : Source.CatalogueSource.Code (suc n)}
  → Strong (Bracket.erase b) → Neutral x
  → Strong (apply-image (function-image cls Γ a A b) x)
function-apply-neutral cls Γ a {A} {b = b} nb nx =
  apply-neutral (function-image cls Γ a A b) nb nx
