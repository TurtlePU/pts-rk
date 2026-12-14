{-# OPTIONS --cubical --safe --guardedness #-}
module NativeCompactEquivalence where

-- Five explicit economies and six-rule simulation.  No original-typing
-- rule is added to either Hilbert derivation family.
open import PTSPrelude
open import FiniteSyntax using (fsuc; fzero)
import Cubical.HITs.PropositionalTruncation as PT
import NativeCompactCatalogue as Compact
import NativeLiteralCatalogue as Full
import NativeTyping as N
import NativeAlgebra as A
import NativeLeibniz as L
import NativeCombinators as NC
import BoundedReduction as R
module C = Compact.Theory
module F = Full.Theory

private
  K₁ : (a : Nat) → N.Term zero → N.Term zero
  K₁ a B = R.pi (R.U a) (L.arrow (R.shift B) (L.arrow (R.var fzero) (R.shift B)))
  K₂ : N.Term zero → N.Term zero → N.Term zero
  K₂ A B = L.arrow B (L.arrow A B)
  specialize₂ : (a : Nat) (A B : N.Term zero)
    → R.substitute (L.arrow (R.shift B) (L.arrow (R.var fzero) (R.shift B))) A ≡ K₂ A B
  specialize₂ a A B = L.arrow-replace (R.single A) (R.shift B) (L.arrow (R.var fzero) (R.shift B))
    ∙ cong₂ L.arrow (A.substitute-shift B A)
      (L.arrow-replace (R.single A) (R.var fzero) (R.shift B)
        ∙ cong (L.arrow A) (A.substitute-shift B A))

  arrow-apply : {f x A B : N.Term zero} → C.Derivation f (L.arrow A B) → C.Derivation x A
    → C.Derivation (R.app f x) B
  arrow-apply {x = x} {B = B} hf hx = subst (C.Derivation _) (A.substitute-shift B x) (C.application hf hx)

constant : {D E t : N.Term zero} (a b : Nat)
  → C.Derivation D (R.U a) → C.Derivation E (R.U b) → C.Derivation t E
  → C.Derivation (R.lam D (R.shift t)) (L.arrow D E)
constant {D} {E} {t} a b hD hE ht = C.subject-reduction (arrow-apply second ht) forward
  where
  first : C.Derivation (R.app (Compact.subject (Compact.K1 b a)) E) (K₁ a E)
  first = subst (C.Derivation _)
    (sym (cong (R.pi (R.U a)) (cong (R.pi (R.shift E)) (L.arrow-rename fsuc (R.var fzero) (R.shift E)))))
    (C.application (C.atom-rule (Compact.K1 b a)) hE)
  second : C.Derivation (R.app (R.app (Compact.subject (Compact.K1 b a)) E) D) (K₂ D E)
  second = subst (C.Derivation _) (specialize₂ a D E) (C.application first hD)
  forward : R.Steps (R.app (R.app (R.app (Compact.subject (Compact.K1 b a)) E) D) t)
    (R.lam D (R.shift t))
  forward = subst (R.Steps _) (cong (λ D′ → R.lam D′ (R.shift t)) (A.substitute-shift D t))
    (R.next (R.app-left (R.app-left R.beta)) (R.next (R.app-left R.beta) (R.next R.beta R.done)))

product : {D f : N.Term zero} (a b : Nat) → C.Derivation D (R.U a)
  → C.Derivation f (R.pi D (R.U b))
  → C.Derivation (R.pi D (R.app (R.shift f) (R.var fzero))) (R.U (max (suc a) b))
product {D} {f} a b hD hf = C.subject-reduction
  (C.application (C.application (C.atom-rule (Compact.P1 a b)) hD) hf) (NC.P-beta a b D f)

p4 : (a c : Nat) → C.Derivation (Full.subject (Full.P4 a c)) (Full.classifier (Full.P4 a c))
p4 a c = constant zero zero (C.universe-rule a) (C.universe-rule zero) (C.universe-rule c)
p5 : (a c : Nat) → C.Derivation (Full.subject (Full.P5 a c)) (Full.classifier (Full.P5 a c))
p5 a c = C.subject-reduction (product zero zero (C.universe-rule a) (p4 a c))
  (R.steps-pi R.done (R.next R.beta R.done))
k13 : (a b c : Nat) → C.Derivation (Full.subject (Full.K13 a b c)) (Full.classifier (Full.K13 a b c))
k13 a b c = constant zero zero (C.universe-rule a) (C.universe-rule 1) (p5 b c)
k14 : (a b c : Nat) → C.Derivation (Full.subject (Full.K14 a b c)) (Full.classifier (Full.K14 a b c))
k14 a b c = constant zero 1 (C.universe-rule a) (p5 b zero) (p4 b c)
k12 : (a b c : Nat) → C.Derivation (Full.subject (Full.K12 a b c)) (Full.classifier (Full.K12 a b c))
k12 a b c = C.subject-reduction (product zero 1 (C.universe-rule a) (k13 a b c))
  (R.steps-pi R.done (R.next R.beta R.done))

atom : (h : Full.Label) → C.Derivation (Full.subject h) (Full.classifier h)
atom (Full.P1 a b) = C.atom-rule (Compact.P1 a b)
atom (Full.P2 a b c) = C.atom-rule (Compact.P2 a b c)
atom (Full.P3 a b c) = C.atom-rule (Compact.P3 a b c)
atom (Full.P4 a b) = p4 a b
atom (Full.P5 a b) = p5 a b
atom (Full.P6 a b) = C.atom-rule (Compact.P6 a b)
atom (Full.P7 a b c) = C.atom-rule (Compact.P7 a b c)
atom (Full.P8 a b c) = C.atom-rule (Compact.P8 a b c)
atom (Full.P9 a b c) = C.atom-rule (Compact.P9 a b c)
atom (Full.P10 a b c) = C.atom-rule (Compact.P10 a b c)
atom (Full.P11 a b c) = C.atom-rule (Compact.P11 a b c)
atom (Full.I1 a) = C.atom-rule (Compact.I1 a)
atom (Full.I2 a) = C.atom-rule (Compact.I2 a)
atom (Full.I3 a) = C.atom-rule (Compact.I3 a)
atom (Full.I4 a) = C.atom-rule (Compact.I4 a)
atom (Full.I5 a b) = C.atom-rule (Compact.I5 a b)
atom (Full.I6 a b) = C.atom-rule (Compact.I6 a b)
atom (Full.I7 a b) = C.atom-rule (Compact.I7 a b)
atom (Full.K1 a b) = C.atom-rule (Compact.K1 a b)
atom (Full.K2 a b) = C.atom-rule (Compact.K2 a b)
atom (Full.K3 a b) = C.atom-rule (Compact.K3 a b)
atom (Full.K4 a b) = C.atom-rule (Compact.K4 a b)
atom (Full.K5 a b) = C.atom-rule (Compact.K5 a b)
atom (Full.K6 a b) = C.atom-rule (Compact.K6 a b)
atom (Full.K7 a b c) = C.atom-rule (Compact.K7 a b c)
atom (Full.K8 a b c) = C.atom-rule (Compact.K8 a b c)
atom (Full.K9 a b c) = C.atom-rule (Compact.K9 a b c)
atom (Full.K10 a b c) = C.atom-rule (Compact.K10 a b c)
atom (Full.K11 a b c) = C.atom-rule (Compact.K11 a b c)
atom (Full.K12 a b c) = k12 a b c
atom (Full.K13 a b c) = k13 a b c
atom (Full.K14 a b c) = k14 a b c
atom (Full.K15 a b c) = C.atom-rule (Compact.K15 a b c)
atom (Full.K16 a b c) = C.atom-rule (Compact.K16 a b c)
atom (Full.K17 a b c) = C.atom-rule (Compact.K17 a b c)
atom (Full.K18 a b c) = C.atom-rule (Compact.K18 a b c)
atom (Full.S1 a b c d) = C.atom-rule (Compact.S1 a b c d)
atom (Full.S2 a b c d) = C.atom-rule (Compact.S2 a b c d)
atom (Full.S3 a b c d) = C.atom-rule (Compact.S3 a b c d)
atom (Full.S4 a b c d) = C.atom-rule (Compact.S4 a b c d)
atom (Full.S5 a b c d) = C.atom-rule (Compact.S5 a b c d)
atom (Full.S6 a b c d) = C.atom-rule (Compact.S6 a b c d)
atom (Full.S7 a b c d) = C.atom-rule (Compact.S7 a b c d)
atom (Full.S8 a b c d) = C.atom-rule (Compact.S8 a b c d)
atom (Full.S9 a b c d) = C.atom-rule (Compact.S9 a b c d)
atom (Full.S10 a b c d) = C.atom-rule (Compact.S10 a b c d)
atom (Full.S11 a b c d) = C.atom-rule (Compact.S11 a b c d)
atom (Full.S12 a b c d) = C.atom-rule (Compact.S12 a b c d)
atom (Full.S13 a b c d) = C.atom-rule (Compact.S13 a b c d)
atom (Full.S14 a b c d) = C.atom-rule (Compact.S14 a b c d)
atom (Full.S15 a b c d) = C.atom-rule (Compact.S15 a b c d)
atom (Full.S16 a b c d) = C.atom-rule (Compact.S16 a b c d)
atom (Full.S17 a b c d) = C.atom-rule (Compact.S17 a b c d)
atom (Full.S18 a b c d) = C.atom-rule (Compact.S18 a b c d)
atom (Full.S19 a b c d) = C.atom-rule (Compact.S19 a b c d)
atom (Full.S20 a b c d) = C.atom-rule (Compact.S20 a b c d)
atom (Full.S21 a b c d) = C.atom-rule (Compact.S21 a b c d)
atom (Full.S22 a b c d) = C.atom-rule (Compact.S22 a b c d)
atom (Full.S23 a b c d) = C.atom-rule (Compact.S23 a b c d)
atom (Full.S24 a b c d) = C.atom-rule (Compact.S24 a b c d)
atom (Full.S25 a b c d) = C.atom-rule (Compact.S25 a b c d)
atom (Full.S26 a b c d) = C.atom-rule (Compact.S26 a b c d)
atom (Full.S27 a b c d) = C.atom-rule (Compact.S27 a b c d)
atom (Full.S28 a b c d) = C.atom-rule (Compact.S28 a b c d)
atom (Full.S29 a b c d) = C.atom-rule (Compact.S29 a b c d)
atom (Full.S30 a b c d) = C.atom-rule (Compact.S30 a b c d)

full-to-compact : ∀ {t A} → F.Derivation t A → C.Derivation t A
full-to-compact (F.universe-rule i) = C.universe-rule i
full-to-compact (F.atom-rule h) = atom h
full-to-compact (F.application f x) = C.application (full-to-compact f) (full-to-compact x)
full-to-compact (F.conversion t A e) = C.conversion (full-to-compact t) (full-to-compact A) e
full-to-compact (F.subject-reduction t p) = C.subject-reduction (full-to-compact t) p
full-to-compact (F.type-reduction t p) = C.type-reduction (full-to-compact t) p

compact-to-full : ∀ {t A} → C.Derivation t A → F.Derivation t A
compact-to-full (C.universe-rule i) = F.universe-rule i
compact-to-full (C.atom-rule h) = F.atom-rule (Compact.embed h)
compact-to-full (C.application f x) = F.application (compact-to-full f) (compact-to-full x)
compact-to-full (C.conversion t A e) = F.conversion (compact-to-full t) (compact-to-full A) e
compact-to-full (C.subject-reduction t p) = F.subject-reduction (compact-to-full t) p
compact-to-full (C.type-reduction t p) = F.type-reduction (compact-to-full t) p

complete : ∀ {t A} → F.Derives t A → C.Derives t A
complete = PT.map full-to-compact
conservative : ∀ {t A} → C.Derives t A → F.Derives t A
conservative = PT.map compact-to-full
