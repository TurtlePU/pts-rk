{-# OPTIONS --cubical --safe --guardedness #-}
module NativeApplicativeHilbert where

-- Literal closed Hilbert inference over a specified atomic vocabulary.
-- Atomic soundness is ordinary original typing of the given declarations;
-- there is no native-typing or completeness rule in Derivation.
open import PTSPrelude
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as PT
open PT using (∥_∥₁; ∣_∣₁; squash₁)
import NativeTyping as N
import NativeInversion as Inversion
import NativePreservation as Preservation
import NativeConfluence as Confluence
import NativeAlgebra as Algebra
import BoundedReduction as Raw

record Vocabulary : Set₁ where
  field
    Label : Set
    subject classifier : Label → N.Term zero
    atom-typed : (h : Label) → N.Typ N.empty (subject h) (classifier h)

module Theory (V : Vocabulary) where
  open Vocabulary V

  data Code : Set where
    universe : Nat → Code
    atom : Label → Code
    apply : Code → Code → Code

  expand : Code → N.Term zero
  expand (universe i) = Raw.U i
  expand (atom h) = subject h
  expand (apply f x) = Raw.app (expand f) (expand x)

  data Derivation : N.Term zero → N.Term zero → Set where
    universe-rule : (i : Nat) → Derivation (Raw.U i) (Raw.U zero)
    atom-rule : (h : Label) → Derivation (subject h) (classifier h)
    application : ∀ {f x A B} → Derivation f (Raw.pi A B) → Derivation x A
      → Derivation (Raw.app f x) (Raw.substitute B x)
    conversion : ∀ {t A B r} → Derivation t A → Derivation B (Raw.U r)
      → N.Beta A B → Derivation t B
    subject-reduction : ∀ {t u A} → Derivation t A → Raw.Steps t u → Derivation u A
    type-reduction : ∀ {t A B} → Derivation t A → Raw.Steps A B → Derivation t B

  Derives : N.Term zero → N.Term zero → Set
  Derives t A = ∥ Derivation t A ∥₁

  sound : ∀ {t A} → Derivation t A → N.Typ N.empty t A
  sound (universe-rule i) = N.universe i
  sound (atom-rule h) = atom-typed h
  sound (application f x) = N.application (sound f) (sound x)
  sound (conversion t A e) = N.conversion (sound t) (sound A) e
  sound (subject-reduction t p) = Preservation.subject-reductions N.wf-empty (sound t) p
  sound (type-reduction t p) = N.conversion (sound t)
    (Preservation.subject-reductions N.wf-empty
      (snd (Preservation.type-correct N.wf-empty (sound t))) p)
    (Confluence.steps-beta p)

  Convertible : Code → N.Term zero → Set
  Convertible c A = Σ (N.Term zero) (λ T → Derivation (expand c) T × N.Beta T A)

  change : ∀ {c A B} → Convertible c A → N.Beta A B → Convertible c B
  change (T , h , e) p = T , h , N.beta-trans e p

  private
    -- The view is obtained by matching a general term, avoiding a forced
    -- indexed match on a reduction's result.
    pi-shape : (t : N.Term zero) → Confluence.IsPi t
      → t ≡ Raw.pi (Confluence.pi-domain t) (Confluence.pi-body t)
    pi-shape (Raw.pi A B) h = refl
    pi-shape (Raw.U i) ()
    pi-shape (Raw.var i) ()
    pi-shape (Raw.lam A t) ()
    pi-shape (Raw.app f x) ()

  apply-convertible : ∀ {f x A B} → Convertible f (Raw.pi A B) → Convertible x A
    → Convertible (apply f x) (Raw.substitute B (expand x))
  apply-convertible {f} {x} {A} {B} (T , hf , ef) (X , hx , ex)
    with Confluence.beta-common-reduct ef
  ... | P , tp , pp with Confluence.steps-pi-parts pp tt
  ... | is-pi , ap , bp with Confluence.beta-common-reduct
    (N.beta-trans ex (Confluence.steps-beta ap))
  ... | D , xd , ad = Raw.substitute (Confluence.pi-body P) (expand x) ,
    application
      (type-reduction hf (Raw.steps-trans
        (subst (Raw.Steps T) (pi-shape P is-pi) tp) (Raw.steps-pi ad Raw.done)))
      (type-reduction hx xd) ,
    N.beta-sym (Algebra.beta-replace (Raw.single (expand x)) (Confluence.steps-beta bp))

  -- Structural induction on the actual supplied applicative code. Native
  -- inversion only exposes typing premises; it never constructs H evidence.
  native-convertible : (c : Code) {A : N.Term zero}
    → N.Typ N.empty (expand c) A → Convertible c A
  native-convertible (universe i) h = Raw.U zero , universe-rule i ,
    Inversion.universe-inversion h
  native-convertible (atom a) h = classifier a , atom-rule a ,
    Inversion.uniqueness (atom-typed a) h
  native-convertible (apply f x) h with Inversion.app-inversion h
  ... | A , B , hf , hx , e = change {c = apply f x}
    (apply-convertible {f = f} {x = x} {A = A} {B = B} (native-convertible f hf) (native-convertible x hx)) e

  at-sort : ∀ {c r} → Convertible c (Raw.U r) → Derivation (expand c) (Raw.U r)
  at-sort (T , h , e) = type-reduction h (Confluence.beta-to-normal e tt)

  native-at-sort : (c : Code) {r : Nat} → N.Typ N.empty (expand c) (Raw.U r)
    → Derivation (expand c) (Raw.U r)
  native-at-sort c h = at-sort {c = c} (native-convertible c h)

  native-exact : (c : Code) {A : N.Term zero} {r : Nat}
    → N.Typ N.empty (expand c) A → Derivation A (Raw.U r) → Derivation (expand c) A
  native-exact c h hA with native-convertible c h
  ... | T , hc , e = conversion hc hA e

  native-applicative : (c a : Code) → N.Typ N.empty (expand c) (expand a)
    → Derivation (expand c) (expand a)
  native-applicative c a h = native-exact c h
    (native-at-sort a (snd (Preservation.type-correct N.wf-empty h)))

  forward-programs : (c a : Code) {t A : N.Term zero} {r : Nat}
    → N.Typ N.empty (expand c) A → N.Typ N.empty (expand a) (Raw.U r)
    → Raw.Steps (expand c) t → Raw.Steps (expand a) A → Derivation t A
  forward-programs c a hc ha pt pA = subject-reduction
    (native-exact c hc (subject-reduction (native-at-sort a ha) pA)) pt

-- Replacing atomic names by independently typed, forward-expanding programs
-- preserves ordinary typing of every supplied applicative source program.
module Replacement (V W : Vocabulary) where
  private module Source = Theory V
  private module Target = Theory W
  record Atomic : Set where
    field
      code : Vocabulary.Label V → Target.Code
      typed : (h : Vocabulary.Label V) → N.Typ N.empty
        (Target.expand (code h)) (Vocabulary.classifier V h)
      forward : (h : Vocabulary.Label V) → Raw.Steps
        (Target.expand (code h)) (Vocabulary.subject V h)

  module Apply (replacement : Atomic) where
    open Atomic replacement
    translate : Source.Code → Target.Code
    translate (Source.universe i) = Target.universe i
    translate (Source.atom h) = code h
    translate (Source.apply f x) = Target.apply (translate f) (translate x)

    forward-code : (c : Source.Code) → Raw.Steps
      (Target.expand (translate c)) (Source.expand c)
    forward-code (Source.universe i) = Raw.done
    forward-code (Source.atom h) = forward h
    forward-code (Source.apply f x) = Raw.steps-app (forward-code f) (forward-code x)

    typing : (c : Source.Code) {A : N.Term zero}
      → N.Typ N.empty (Source.expand c) A → N.Typ N.empty (Target.expand (translate c)) A
    typing (Source.universe i) h = h
    typing (Source.atom a) h = N.conversion (typed a)
      (snd (Preservation.type-correct N.wf-empty h))
      (Inversion.uniqueness (Vocabulary.atom-typed V a) h)
    typing (Source.apply f x) h with Inversion.app-inversion h
    ... | A , B , hf , hx , e = N.conversion
      (N.application (typing f hf) (typing x hx))
      (snd (Preservation.type-correct N.wf-empty h))
      (N.beta-trans (Algebra.beta-substitute-argument B
        (Confluence.steps-beta (forward-code x))) e)
