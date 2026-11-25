{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralNonSDomains where

-- All 21 non-S domain-prefix positions, with genuine typed literal code.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueBasis as B
import CatalogueStages as S
import NativeCatalogueTelescope as T
import NativeTyping as N
import BoundedReduction as R
import NativeLiteralCatalogue as At
import NativeLiteralPrograms as P
import NativeLiteralArrow as Arrow
import NativeLiteralProductFolding as Fold
import NativeLiteralReplacement as Rep

private
  literal : (s : S.Scheme) (h : At.Label) → At.subject h ≡ T.subject s → Rep.Program s
  literal s h p = Rep.from-open s (P.atom h) (At.classifier h , At.scheme-typed N.empty h)
    (subst (R.Steps _) p R.done)
  universe : (s : S.Scheme) (a : Nat) → R.U a ≡ T.subject s → Rep.Program s
  universe s a p = Rep.from-open s (P.universe a) (R.U zero , N.universe a)
    (subst (R.Steps _) p R.done)

module Identity (a : Nat) where
  code1 : P.Code zero
  code1 = P.apply (P.atom (At.I1 zero)) (P.universe a)
  typed1 : N.Typ N.empty (P.expand code1) (R.pi (R.U a) (R.U a))
  typed1 = N.application (At.scheme-typed N.empty (At.I1 zero)) (N.universe a)
  forward1 : R.Steps (P.expand code1) (R.lam (R.U a) (R.var fzero))
  forward1 = R.rounds-sound 1 (P.expand code1)
  module F = Fold.Outer a a code1
  code0 = F.code
  typed0 = F.typed typed1
  forward0 = F.forward forward1

module KThird (a b : Nat) where
  code2 : P.Code zero
  code2 = P.apply (P.apply (P.atom (At.K1 zero zero)) (P.universe a)) (P.universe b)
  typed2 : N.Typ N.empty (P.expand code2) (R.pi (R.U a) (R.pi (R.U b) (R.U a)))
  typed2 = N.application (N.application (At.scheme-typed N.empty (At.K1 zero zero)) (N.universe a))
    (N.universe b)
  forward2 : R.Steps (P.expand code2) (R.lam (R.U a) (R.lam (R.U b) (R.var (fsuc fzero))))
  forward2 = R.rounds-sound 2 (P.expand code2)
  module Inner = Fold.Inner a b a code2
  code1 = Inner.code
  typed1 = Inner.typed typed2
  forward1 = Inner.forward forward2
  module Outer = Fold.Outer a (max 1 a) code1
  code0 = Outer.code
  typed0 = Outer.typed typed1
  forward0 = Outer.forward forward1

module KFourth (a b : Nat) where
  r = max (suc a) b
  code3 : P.Code zero
  code3 = P.apply (P.atom (At.K1 zero a)) (P.universe b)
  typed3 : N.Typ N.empty (P.expand code3)
    (R.pi (R.U a) (R.pi (R.U b) (R.pi (R.var (fsuc fzero)) (R.U b))))
  typed3 = N.application (At.scheme-typed N.empty (At.K1 zero a)) (N.universe b)
  forward3 : R.Steps (P.expand code3)
    (R.lam (R.U a) (R.lam (R.U b) (R.lam (R.var (fsuc fzero)) (R.var (fsuc fzero)))))
  forward3 = R.rounds-sound 1 (P.expand code3)
  module A = Arrow.Arrow a b
  code2 : P.Code zero
  code2 = A.code
  typed2 = A.typed N.empty N.wf-empty
  forward2 = A.forward {n = zero}
  module Inner = Fold.Inner a b r code2
  code1 = Inner.code
  typed1 = Inner.typed typed2
  forward1 = Inner.forward forward2
  module Outer = Fold.Outer a (max 1 r) code1
  code0 = Outer.code
  typed0 = Outer.typed typed1
  forward0 = Outer.forward forward1

K-certificate : (a : Nat) → (b : Nat) → (j : Fin 4) (e : Fin (suc (S.index j))) → Rep.Program (S.domain-prefix (B.K a b) j e)
K-certificate a b j =
  S.fin-cases (λ i → (e : Fin (suc (S.index i))) → Rep.Program (S.domain-prefix (B.K a b) i e)) j
    (λ e →
  S.fin-cases (λ i → Rep.Program (S.domain-prefix (B.K a b) fzero i)) e
    (universe (S.domain-prefix (B.K a b) fzero fzero) a refl) (λ ())) (λ j0 →
  S.fin-cases (λ i → (e : Fin (suc (S.index (fsuc i)))) → Rep.Program (S.domain-prefix (B.K a b) (fsuc i) e)) j0
    (λ e →
  S.fin-cases (λ i → Rep.Program (S.domain-prefix (B.K a b) (fsuc fzero) i)) e
    (literal (S.domain-prefix (B.K a b) (fsuc fzero) fzero) (At.P5 a b) refl) (λ u0 →
  S.fin-cases (λ i → Rep.Program (S.domain-prefix (B.K a b) (fsuc fzero) (fsuc i))) u0
    (literal (S.domain-prefix (B.K a b) (fsuc fzero) (fsuc fzero)) (At.P4 a b) refl) (λ ()))) (λ j1 →
  S.fin-cases (λ i → (e : Fin (suc (S.index (fsuc (fsuc i))))) → Rep.Program (S.domain-prefix (B.K a b) (fsuc (fsuc i)) e)) j1
    (λ e →
  S.fin-cases (λ i → Rep.Program (S.domain-prefix (B.K a b) (fsuc (fsuc fzero)) i)) e
    (Rep.from-open (S.domain-prefix (B.K a b) (fsuc (fsuc fzero)) fzero) (KThird.code0 a b) (_ , KThird.typed0 a b) (KThird.forward0 a b)) (λ u0 →
  S.fin-cases (λ i → Rep.Program (S.domain-prefix (B.K a b) (fsuc (fsuc fzero)) (fsuc i))) u0
    (Rep.from-open (S.domain-prefix (B.K a b) (fsuc (fsuc fzero)) (fsuc fzero)) (KThird.code1 a b) (_ , KThird.typed1 a b) (KThird.forward1 a b)) (λ u1 →
  S.fin-cases (λ i → Rep.Program (S.domain-prefix (B.K a b) (fsuc (fsuc fzero)) (fsuc (fsuc i)))) u1
    (Rep.from-open (S.domain-prefix (B.K a b) (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) (KThird.code2 a b) (_ , KThird.typed2 a b) (KThird.forward2 a b)) (λ ())))) (λ j2 →
  S.fin-cases (λ i → (e : Fin (suc (S.index (fsuc (fsuc (fsuc i)))))) → Rep.Program (S.domain-prefix (B.K a b) (fsuc (fsuc (fsuc i))) e)) j2
    (λ e →
  S.fin-cases (λ i → Rep.Program (S.domain-prefix (B.K a b) (fsuc (fsuc (fsuc fzero))) i)) e
    (Rep.from-open (S.domain-prefix (B.K a b) (fsuc (fsuc (fsuc fzero))) fzero) (KFourth.code0 a b) (_ , KFourth.typed0 a b) (KFourth.forward0 a b)) (λ u0 →
  S.fin-cases (λ i → Rep.Program (S.domain-prefix (B.K a b) (fsuc (fsuc (fsuc fzero))) (fsuc i))) u0
    (Rep.from-open (S.domain-prefix (B.K a b) (fsuc (fsuc (fsuc fzero))) (fsuc fzero)) (KFourth.code1 a b) (_ , KFourth.typed1 a b) (KFourth.forward1 a b)) (λ u1 →
  S.fin-cases (λ i → Rep.Program (S.domain-prefix (B.K a b) (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc i)))) u1
    (Rep.from-open (S.domain-prefix (B.K a b) (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero))) (KFourth.code2 a b) (_ , KFourth.typed2 a b) (KFourth.forward2 a b)) (λ u2 →
  S.fin-cases (λ i → Rep.Program (S.domain-prefix (B.K a b) (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc i))))) u2
    (Rep.from-open (S.domain-prefix (B.K a b) (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero)))) (KFourth.code3 a b) (_ , KFourth.typed3 a b) (KFourth.forward3 a b)) (λ ()))))) (λ ()))))

P-certificate : (a : Nat) → (b : Nat) → (j : Fin 2) (e : Fin (suc (S.index j))) → Rep.Program (S.domain-prefix (B.P a b) j e)
P-certificate a b j =
  S.fin-cases (λ i → (e : Fin (suc (S.index i))) → Rep.Program (S.domain-prefix (B.P a b) i e)) j
    (λ e →
  S.fin-cases (λ i → Rep.Program (S.domain-prefix (B.P a b) fzero i)) e
    (universe (S.domain-prefix (B.P a b) fzero fzero) a refl) (λ ())) (λ j0 →
  S.fin-cases (λ i → (e : Fin (suc (S.index (fsuc i)))) → Rep.Program (S.domain-prefix (B.P a b) (fsuc i) e)) j0
    (λ e →
  S.fin-cases (λ i → Rep.Program (S.domain-prefix (B.P a b) (fsuc fzero) i)) e
    (literal (S.domain-prefix (B.P a b) (fsuc fzero) fzero) (At.I5 a b) refl) (λ u0 →
  S.fin-cases (λ i → Rep.Program (S.domain-prefix (B.P a b) (fsuc fzero) (fsuc i))) u0
    (literal (S.domain-prefix (B.P a b) (fsuc fzero) (fsuc fzero)) (At.I6 a b) refl) (λ ()))) (λ ()))

I1-certificate : (a : Nat) → (j : Fin 2) (e : Fin (suc (S.index j))) → Rep.Program (S.domain-prefix (B.I1 a) j e)
I1-certificate a j =
  S.fin-cases (λ i → (e : Fin (suc (S.index i))) → Rep.Program (S.domain-prefix (B.I1 a) i e)) j
    (λ e →
  S.fin-cases (λ i → Rep.Program (S.domain-prefix (B.I1 a) fzero i)) e
    (universe (S.domain-prefix (B.I1 a) fzero fzero) a refl) (λ ())) (λ j0 →
  S.fin-cases (λ i → (e : Fin (suc (S.index (fsuc i)))) → Rep.Program (S.domain-prefix (B.I1 a) (fsuc i) e)) j0
    (λ e →
  S.fin-cases (λ i → Rep.Program (S.domain-prefix (B.I1 a) (fsuc fzero) i)) e
    (Rep.from-open (S.domain-prefix (B.I1 a) (fsuc fzero) fzero) (Identity.code0 a) (_ , Identity.typed0 a) (Identity.forward0 a)) (λ u0 →
  S.fin-cases (λ i → Rep.Program (S.domain-prefix (B.I1 a) (fsuc fzero) (fsuc i))) u0
    (Rep.from-open (S.domain-prefix (B.I1 a) (fsuc fzero) (fsuc fzero)) (Identity.code1 a) (_ , Identity.typed1 a) (Identity.forward1 a)) (λ ()))) (λ ()))

I6-certificate : (a : Nat) → (b : Nat) → (j : Fin 1) (e : Fin (suc (S.index j))) → Rep.Program (S.domain-prefix (B.I6 a b) j e)
I6-certificate a b j =
  S.fin-cases (λ i → (e : Fin (suc (S.index i))) → Rep.Program (S.domain-prefix (B.I6 a b) i e)) j
    (λ e →
  S.fin-cases (λ i → Rep.Program (S.domain-prefix (B.I6 a b) fzero i)) e
    (universe (S.domain-prefix (B.I6 a b) fzero fzero) a refl) (λ ())) (λ ())

I7-certificate : (a : Nat) → (b : Nat) → (j : Fin 2) (e : Fin (suc (S.index j))) → Rep.Program (S.domain-prefix (B.I7 a b) j e)
I7-certificate a b j =
  S.fin-cases (λ i → (e : Fin (suc (S.index i))) → Rep.Program (S.domain-prefix (B.I7 a b) i e)) j
    (λ e →
  S.fin-cases (λ i → Rep.Program (S.domain-prefix (B.I7 a b) fzero i)) e
    (universe (S.domain-prefix (B.I7 a b) fzero fzero) a refl) (λ ())) (λ j0 →
  S.fin-cases (λ i → (e : Fin (suc (S.index (fsuc i)))) → Rep.Program (S.domain-prefix (B.I7 a b) (fsuc i) e)) j0
    (λ e →
  S.fin-cases (λ i → Rep.Program (S.domain-prefix (B.I7 a b) (fsuc fzero) i)) e
    (Rep.from-open (S.domain-prefix (B.I7 a b) (fsuc fzero) fzero) (Identity.code0 a) (_ , Identity.typed0 a) (Identity.forward0 a)) (λ u0 →
  S.fin-cases (λ i → Rep.Program (S.domain-prefix (B.I7 a b) (fsuc fzero) (fsuc i))) u0
    (Rep.from-open (S.domain-prefix (B.I7 a b) (fsuc fzero) (fsuc fzero)) (Identity.code1 a) (_ , Identity.typed1 a) (Identity.forward1 a)) (λ ()))) (λ ()))

P3-certificate : (a : Nat) → (b : Nat) → (c : Nat) → (j : Fin 1) (e : Fin (suc (S.index j))) → Rep.Program (S.domain-prefix (B.P3 a b c) j e)
P3-certificate a b c j =
  S.fin-cases (λ i → (e : Fin (suc (S.index i))) → Rep.Program (S.domain-prefix (B.P3 a b c) i e)) j
    (λ e →
  S.fin-cases (λ i → Rep.Program (S.domain-prefix (B.P3 a b c) fzero i)) e
    (universe (S.domain-prefix (B.P3 a b c) fzero fzero) a refl) (λ ())) (λ ())
