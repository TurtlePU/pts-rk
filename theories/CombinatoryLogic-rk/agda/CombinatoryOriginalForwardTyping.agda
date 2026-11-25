{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryOriginalForwardTyping where

-- Unconditional closed ORIGINAL typing yields an actual annotated applicative
-- program, typed by the ORIGINAL six rules at the exact original classifier,
-- with a forward reduction to the literal original annotated subject.
-- This is not a theorem about the separate Rocq literal Hilbert catalogue.
open import PTSPrelude
import Cubical.HITs.PropositionalTruncation as PT
open PT using (∥_∥₁; ∣_∣₁)
open import Cubical.Data.Unit using (Unit; tt)
import StrongCombinatory as C
import NativeTyping as N
import NativePreservation as Preservation
import BoundedReduction as Raw
import AnnotatedCombinatorySource as Annotated
import CombinatoryOriginalContexts as Context
import CombinatoryOriginalOperationComparison as Comparison
import NativeStrongOperations as Operations
import NativeStrongReadout as Native
import CombinatoryRealizationRawSoundness as Sound
import CombinatoryNativeAnnotations as Ann
import CombinatoryForwardFrames as F
import CombinatoryOriginalForward as Forward
private module S = Annotated.CatalogueSource
private module Original = Comparison.Interpret Operations.operations Native.readout Operations.scoped
private module Readout = Sound.Readout Native.readout
private module RawSound = Sound.Interpret Native.readout

record Program (t A : N.Term zero) : Set where
  constructor program
  field
    code : S.Code zero
    typed : N.Typ N.empty (Ann.expand code) A
    coherent : Ann.Coherent N.empty code
    forward : Raw.Steps (Ann.expand code) t

private
  EmptyResult : (n : Nat) → N.Context n → Set
  EmptyResult zero Γ = Γ ≡ N.empty
  EmptyResult (suc n) Γ = Unit
  empty-result : ∀ {n} (Γ : N.Context n) → EmptyResult n Γ
  empty-result N.empty = refl
  empty-result (N.extend Γ A) = tt
  empty-context : (Γ : N.Context zero) → Γ ≡ N.empty
  empty-context = empty-result

  empty-world : F.actual S.empty ≡ (C.empty , C.emptyEnv)
  empty-world i = C.empty , funExt {f = S.environment S.empty} {g = C.emptyEnv} (λ ()) i

  steps-beta : ∀ {n} {t u : N.Term n} → Raw.Steps t u → N.Beta t u
  steps-beta Raw.done = N.beta-refl
  steps-beta (Raw.next s p) = N.beta-trans (N.beta-step s) (steps-beta p)

closed : ∀ {t A} → N.Typ N.empty t A → ∥ Program t A ∥₁
closed {t} {A} ht = PT.map make
  (Forward.forward (Context.Typed.subject quotation) S.empty empty-world)
  where
  quotation = Original.typing Context.empty ht
  sorted = Preservation.type-correct N.wf-empty ht
  make : F.Witness S.empty (F.pull empty-world (Context.Typed.value quotation)) t
    → Program t A
  make (F.witness code realizes forward) = program code
    (N.conversion source-typed (snd sorted)
      (Preservation.type-stability N.wf-empty source-typed ht (steps-beta forward)))
    (subst (λ Γ → Ann.Coherent Γ code) (empty-context (Readout.context S.empty))
      (Sound.Input.coherent checked)) forward
    where
    checked = RawSound.input-of realizes
    source-typed : N.Typ N.empty (Ann.expand code) (Sound.Input.classifier checked)
    source-typed = subst (λ Γ → N.Typ Γ (Ann.expand code) (Sound.Input.classifier checked))
      (empty-context (Readout.context S.empty)) (Sound.Input.typed checked)

-- The classifier itself has an independently constructed forward program.
-- No recursion on a generated typing proof is used: closed is already total.
record Judgment (t A : N.Term zero) : Set where
  field
    rank : Nat
    subject : Program t A
    classifier : Program A (Raw.U rank)

judgment : ∀ {t A} → N.Typ N.empty t A → ∥ Judgment t A ∥₁
judgment ht = PT.map2 (λ t A → record { rank = fst sorted ; subject = t ; classifier = A })
  (closed ht) (closed (snd sorted))
  where sorted = Preservation.type-correct N.wf-empty ht
