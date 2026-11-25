{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralAtomicReplacement where

-- Assemble the finite literal replacements into the actual annotated
-- compiler's vocabulary. Only domain-prefix certificates are parameters;
-- every other atom is literally a member of the numerical catalogue.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero)
import CatalogueBasis as B
import CatalogueStages as St
import NativeCatalogueTelescope as T
import NativeTyping as N
import BoundedReduction as R
import NativeLiteralCatalogue as L
import NativeLiteralStages as Stages
import NativeLiteralReplacement as Replacement
import NativeApplicativeHilbert as Hilbert
import CombinatoryAnnotatedCode as A
import CombinatoryForwardHilbert as Forward
private module H = L.Theory

record AtomicProgram (h : A.CatalogueAtom) : Set where
  constructor atomic
  field
    code : H.Code
    typed : N.Typ N.empty (H.expand code) (Hilbert.Vocabulary.classifier Forward.catalogue h)
    forward : R.Steps (H.expand code) (Hilbert.Vocabulary.subject Forward.catalogue h)

exact : (h : A.CatalogueAtom) (c : H.Code)
  → H.expand c ≡ Hilbert.Vocabulary.subject Forward.catalogue h → AtomicProgram h
exact h c e = atomic c
  (subst (λ t → N.Typ N.empty t (Hilbert.Vocabulary.classifier Forward.catalogue h))
    (sym e) (Hilbert.Vocabulary.atom-typed Forward.catalogue h))
  (subst (R.Steps (H.expand c)) e R.done)

classifier : (h : B.Atom) → AtomicProgram (A.classifier h)
classifier (B.K a b) = exact (A.classifier (B.K a b)) (H.atom (L.K2 a b)) refl
classifier (B.P a b) = exact (A.classifier (B.P a b)) (H.atom (L.P2 a b (max (suc a) b))) refl
classifier (B.S a b c) = exact (A.classifier (B.S a b c)) (H.atom (L.S2 a b c zero)) refl
classifier (B.I1 a) = exact (A.classifier (B.I1 a)) (H.atom (L.I2 a)) refl
classifier (B.I6 a b) = exact (A.classifier (B.I6 a b)) (H.atom (L.P5 a (suc a))) refl
classifier (B.I7 a b) = exact (A.classifier (B.I7 a b)) (H.atom (L.I5 a zero)) refl
classifier (B.P3 a b c) = exact (A.classifier (B.P3 a b c)) (H.atom (L.P5 a (suc (suc a)))) refl

stage : (s : St.Scheme) → Replacement.Program s → AtomicProgram (A.stage s)
stage s p = atomic (Replacement.Program.code p)
  (subst (N.Typ N.empty (H.expand (Replacement.Program.code p)))
    (sym (T.classifier-exact s)) (Replacement.Program.typed p))
  (Replacement.Program.forward p)

module WithDomains
  (domain : (h : B.Atom) (j : Fin (St.arity h)) (e : Fin (suc (St.index j)))
    → Replacement.Program (St.domain-prefix h j e)) where
  scheme : (s : St.Scheme) → Replacement.Program s
  scheme (St.full h e) = Replacement.from-exact (Stages.full-certificate h e)
  scheme (St.sort-tail h k e d) = Replacement.from-exact (Stages.sort-certificate h k e d)
  scheme (St.domain-prefix h j e) = domain h j e

  atom : (h : A.CatalogueAtom) → AtomicProgram h
  atom (A.base (A.K a b)) = exact (A.base (A.K a b)) (H.atom (L.K1 a b)) refl
  atom (A.base (A.P a b)) = exact (A.base (A.P a b)) (H.atom (L.P1 a b)) refl
  atom (A.base (A.S a b c)) = exact (A.base (A.S a b c)) (H.atom (L.S1 a b c zero)) refl
  atom (A.classifier h) = classifier h
  atom (A.stage s) = stage s (scheme s)
  atom (A.I1 a) = exact (A.I1 a) (H.atom (L.I1 a)) refl
  atom (A.I6 a b) = exact (A.I6 a b) (H.atom (L.I6 a b)) refl
  atom (A.I7 a b) = exact (A.I7 a b) (H.atom (L.I7 a b)) refl
  atom (A.P3 a b c) = exact (A.P3 a b c) (H.atom (L.P3 a b c)) refl

  replacement : Hilbert.Replacement.Atomic Forward.catalogue L.vocabulary
  replacement = record
    { code = λ h → AtomicProgram.code (atom h)
    ; typed = λ h → AtomicProgram.typed (atom h)
    ; forward = λ h → AtomicProgram.forward (atom h)
    }
  module Compiler = Forward.Into L.vocabulary replacement
