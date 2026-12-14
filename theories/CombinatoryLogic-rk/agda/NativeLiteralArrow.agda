{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralArrow where

-- An explicit literal program for the polymorphic arrow.  The first
-- composition abstracts the codomain as data at its fixed universe.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralConstantDomain as CD
import NativeLiteralComposition as Comp
import NativeTyping as N
import NativeLeibniz as L
import NativeAlgebra as A
import NativeConfluence as Conf
import NativeSubstitution as Sub
import DependentCombinatoryReadback as Read
import BoundedReduction as R
private variable n : Nat

module ProductPrefix (d e : Nat) where
  r = max (suc d) e
  s : P.Code n
  s = P.atom (At.S1 zero (suc d) zero zero)
  p1 : P.Code n
  p1 = P.apply s (P.universe d)
  p2 : P.Code n
  p2 = P.apply p1 (P.atom (At.I6 d e))
  p3 : P.Code n
  p3 = P.apply p2 (P.atom (At.P8 d e r))
  code : P.Code n
  code = P.apply p3 (P.atom (At.P1 d e))

  typed : (Γ : N.Context n) → N.WellFormed Γ → P.Typed Γ code
  typed Γ wf = h4
    where
    h0 : P.Typed Γ s
    h0 = At.classifier (At.S1 zero (suc d) zero zero) , At.scheme-typed Γ (At.S1 zero (suc d) zero zero)
    h1 : P.Typed Γ p1
    h1 = P.apply-forward {f = s} {x = P.universe d} wf h0 (N.universe d) R.done N.beta-refl
    h2 : P.Typed Γ p2
    h2 = P.apply-forward {f = p1} {x = P.atom (At.I6 d e)} wf h1
      (At.scheme-typed Γ (At.I6 d e)) (R.rounds-sound 2 (P.expand p1)) (CD.beta-rounds 2 refl)
    h3 : P.Typed Γ p3
    h3 = P.apply-forward {f = p2} {x = P.atom (At.P8 d e r)} wf h2
      (At.scheme-typed Γ (At.P8 d e r)) (R.rounds-sound 4 (P.expand p2)) (CD.beta-rounds 4 refl)
    h4 : P.Typed Γ code
    h4 = P.apply-forward {f = p3} {x = P.atom (At.P1 d e)} wf h3
      (At.scheme-typed Γ (At.P1 d e)) (R.rounds-sound 4 (P.expand p3)) (CD.beta-rounds 4 refl)

  normal : N.Term n
  normal = R.lam (At.subject (At.I5 d e))
    (R.lam (R.U d) (R.pi (R.var fzero)
      (R.app (R.app (R.var (fsuc (fsuc fzero))) (R.var (fsuc fzero))) (R.var fzero))))
  forward : R.Steps (P.expand (code {n})) normal
  forward = R.rounds-sound 4 (P.expand code)
  classifier : N.Term n
  classifier = L.arrow (At.subject (At.I5 d e)) (At.subject (At.P5 d r))
  normal-typed : (Γ : N.Context n) → N.Typ Γ normal classifier
  normal-typed Γ = N.abstraction (At.scheme-typed Γ (At.I5 d e))
    (N.abstraction (N.universe d) (N.product (N.lookup-var fzero)
      (N.application (N.application (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var (fsuc fzero)))
        (N.lookup-var fzero))))
  precisely-typed : (Γ : N.Context n) → N.WellFormed Γ → N.Typ Γ (P.expand code) classifier
  precisely-typed Γ wf = P.retype-forward {t = code} wf (typed Γ wf) (normal-typed Γ) forward

module CodomainFirst (d e : Nat) where
  module Q = ProductPrefix d e
  module D = CD.Prefix d e
  first : P.Code n
  first = P.apply (P.apply (P.atom (At.K1 zero zero)) (P.universe e)) (P.universe d)
  first-typed : (Γ : N.Context n) → N.Typ Γ (P.expand first)
    (L.arrow (R.U e) (At.subject (At.P5 d e)))
  first-typed Γ = N.application (N.application (At.scheme-typed Γ (At.K1 zero zero)) (N.universe e))
    (N.universe d)
  first-normal : N.Term n
  first-normal = R.lam (R.U e) (R.lam (R.U d) (R.var (fsuc fzero)))
  first-forward : R.Steps (P.expand (first {n})) first-normal
  first-forward = R.rounds-sound 2 (P.expand first)

  module C₁ {n : Nat} = Comp.Instance.Applied zero 1 (suc d)
    (P.universe e) (P.atom (At.P5 d e)) (P.atom (At.I5 d e)) (D.p4 {n}) first
  middle : P.Code n
  middle = C₁.program
  middle-typed : (Γ : N.Context n) → N.WellFormed Γ → N.Typ Γ (P.expand middle)
    (L.arrow (R.U e) (At.subject (At.I5 d e)))
  middle-typed Γ wf = C₁.program-typed (N.universe e) (At.scheme-typed Γ (At.P5 d e))
    (At.scheme-typed Γ (At.I5 d e)) (D.precisely-typed Γ wf) (first-typed Γ)
  middle-normal : N.Term n
  middle-normal = R.lam (R.U e) (R.lam (R.U d) (R.lam (R.var fzero) (R.var (fsuc (fsuc fzero)))))
  middle-forward : R.Steps (P.expand (middle {n})) middle-normal
  middle-forward = R.steps-trans C₁.program-forward
    (R.steps-trans (R.steps-lam R.done (R.steps-app (Read.rename-steps fsuc D.forward)
      (R.steps-app (Read.rename-steps fsuc first-forward) R.done)))
      (R.rounds-sound 3 _))

  module C₂ {n : Nat} = Comp.Instance.Applied zero (suc d) 1
    (P.universe e) (P.atom (At.I5 d e)) (P.atom (At.P5 d Q.r)) (Q.code {n}) middle
  code : P.Code n
  code = C₂.program
  classifier : N.Term n
  classifier = R.pi (R.U e) (R.pi (R.U d) (R.U Q.r))
  typed : (Γ : N.Context n) → N.WellFormed Γ → N.Typ Γ (P.expand code) classifier
  typed Γ wf = C₂.program-typed (N.universe e) (At.scheme-typed Γ (At.I5 d e))
    (At.scheme-typed Γ (At.P5 d Q.r)) (Q.precisely-typed Γ wf) (middle-typed Γ wf)
  normal : N.Term n
  normal = R.lam (R.U e) (R.lam (R.U d) (R.pi (R.var fzero) (R.var (fsuc (fsuc fzero)))))
  forward : R.Steps (P.expand (code {n})) normal
  forward = R.steps-trans C₂.program-forward
    (R.steps-trans (R.steps-lam R.done (R.steps-app (Read.rename-steps fsuc Q.forward)
      (R.steps-app (Read.rename-steps fsuc middle-forward) R.done)))
      (R.rounds-sound 3 _))

-- Closed-sort transposition, again with no abstraction premise.
module TransposePrefix (d e r : Nat) where
  s : P.Code n
  s = P.atom (At.S1 zero zero zero zero)
  p1 : P.Code n
  p1 = P.apply s (P.universe e)
  p2 : P.Code n
  p2 = P.apply p1 (P.atom (At.P4 e d))
  code : P.Code n
  code = P.apply p2 (P.atom (At.K14 e d r))
  input : N.Term n
  input = R.pi (R.U e) (R.pi (R.U d) (R.U r))
  output : N.Term n
  output = L.arrow (At.subject (At.P5 e d)) (At.subject (At.P5 e r))
  typed : (Γ : N.Context n) → N.WellFormed Γ → P.Typed Γ code
  typed Γ wf = h3
    where
    h0 : P.Typed Γ s
    h0 = At.classifier (At.S1 zero zero zero zero) , At.scheme-typed Γ (At.S1 zero zero zero zero)
    h1 : P.Typed Γ p1
    h1 = P.apply-forward {f = s} {x = P.universe e} wf h0 (N.universe e) R.done N.beta-refl
    h2 : P.Typed Γ p2
    h2 = P.apply-forward {f = p1} {x = P.atom (At.P4 e d)} wf h1
      (At.scheme-typed Γ (At.P4 e d)) (R.rounds-sound 2 (P.expand p1)) (CD.beta-rounds 4 refl)
    h3 : P.Typed Γ code
    h3 = P.apply-forward {f = p2} {x = P.atom (At.K14 e d r)} wf h2
      (At.scheme-typed Γ (At.K14 e d r)) (R.rounds-sound 4 (P.expand p2)) (CD.beta-rounds 4 refl)
  normal : N.Term n
  normal = R.lam input (R.lam (At.subject (At.P5 e d))
    (R.lam (R.U e) (R.app (R.app (R.var (fsuc (fsuc fzero))) (R.var fzero))
      (R.app (R.var (fsuc fzero)) (R.var fzero)))))
  forward : R.Steps (P.expand (code {n})) normal
  forward = R.rounds-sound 4 (P.expand code)
  normal-typed : (Γ : N.Context n) → N.Typ Γ normal (L.arrow input output)
  normal-typed Γ = N.abstraction (N.product (N.universe e) (N.product (N.universe d) (N.universe r)))
    (N.abstraction (At.scheme-typed _ (At.P5 e d))
      (N.abstraction (N.universe e)
        (N.application (N.application (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var fzero))
          (N.application (N.lookup-var (fsuc fzero)) (N.lookup-var fzero)))))
  precisely-typed : (Γ : N.Context n) → N.WellFormed Γ → N.Typ Γ (P.expand code) (L.arrow input output)
  precisely-typed Γ wf = P.retype-forward {t = code} wf (typed Γ wf) (normal-typed Γ) forward

  module Applied (g : P.Code n) where
    program : P.Code n
    program = P.apply code g
    program-typed : {Γ : N.Context n} → N.WellFormed Γ → N.Typ Γ (P.expand g) input
      → N.Typ Γ (P.expand program) output
    program-typed {Γ} wf hg = L.arrow-apply (precisely-typed Γ wf) hg
    program-normal : N.Term n
    program-normal = R.lam (At.subject (At.P5 e d))
      (R.lam (R.U e) (R.app (R.app (R.shift (R.shift (P.expand g))) (R.var fzero))
        (R.app (R.var (fsuc fzero)) (R.var fzero))))
    program-forward : R.Steps (P.expand program) program-normal
    program-forward = R.steps-trans (R.steps-app forward R.done) (R.next R.beta R.done)

module Transpose {n : Nat} (d e r : Nat) (g : P.Code n) where
  module S = TransposePrefix.Applied d e r g
  k : P.Code n
  k = P.apply (P.apply (P.atom (At.K1 zero zero)) (P.universe d)) (P.universe e)
  k-typed : (Γ : N.Context n) → N.Typ Γ (P.expand k)
    (L.arrow (R.U d) (At.subject (At.P5 e d)))
  k-typed Γ = N.application (N.application (At.scheme-typed Γ (At.K1 zero zero)) (N.universe d))
    (N.universe e)
  k-normal : N.Term n
  k-normal = R.lam (R.U d) (R.lam (R.U e) (R.var (fsuc fzero)))
  k-forward : R.Steps (P.expand k) k-normal
  k-forward = R.rounds-sound 2 (P.expand k)
  module C = Comp.Instance.Applied zero 1 1 (P.universe d)
    (P.atom (At.P5 e d)) (P.atom (At.P5 e r)) S.program k
  code : P.Code n
  code = C.program
  typed : {Γ : N.Context n} → N.WellFormed Γ → N.Typ Γ (P.expand g) (TransposePrefix.input d e r)
    → N.Typ Γ (P.expand code) (R.pi (R.U d) (R.pi (R.U e) (R.U r)))
  typed {Γ} wf hg = C.program-typed (N.universe d) (At.scheme-typed Γ (At.P5 e d))
    (At.scheme-typed Γ (At.P5 e r)) (S.program-typed wf hg) (k-typed Γ)
  normal : N.Term n
  normal = R.lam (R.U d) (R.lam (R.U e)
    (R.app (R.app (R.shift (R.shift (P.expand g))) (R.var fzero)) (R.var (fsuc fzero))))
  forward : R.Steps (P.expand code) normal
  forward = R.steps-trans C.program-forward
    (R.steps-trans (R.steps-lam R.done (R.steps-app (Read.rename-steps fsuc S.program-forward)
      (R.steps-app (Read.rename-steps fsuc k-forward) R.done)))
      (subst (R.Steps _)
        (cong (λ z → R.lam (R.U d) (R.lam (R.U e)
          (R.app (R.app z (R.var fzero)) (R.var (fsuc fzero))))) g-path)
        (R.next (R.lam-right (R.app-right R.beta))
          (R.next (R.lam-right R.beta)
            (R.next (R.lam-right (R.lam-right (R.app-right R.beta))) R.done)))))
    where
    x : N.Term (suc n)
    x = R.lam (R.U e) (R.var (fsuc fzero))
    g-path : R.replace (R.liftSubstitution (R.single x))
      (R.rename (R.liftRenaming (R.liftRenaming fsuc)) (R.shift (R.shift (P.expand g))))
      ≡ R.shift (R.shift (P.expand g))
    g-path = cong (R.replace (R.liftSubstitution (R.single x)))
      (A.rename-shift (R.liftRenaming fsuc) (R.shift (P.expand g))
        ∙ cong R.shift (A.rename-shift fsuc (P.expand g)))
      ∙ A.replace-shift (R.single x) (R.shift (R.shift (P.expand g)))
      ∙ cong R.shift (A.substitute-shift (R.shift (P.expand g)) x)

module Arrow (d e : Nat) where
  module C = CodomainFirst d e
  module T {n : Nat} = Transpose d e (max (suc d) e) (C.code {n})
  code : P.Code n
  code = T.code
  classifier : N.Term n
  classifier = R.pi (R.U d) (R.pi (R.U e) (R.U (max (suc d) e)))
  typed : (Γ : N.Context n) → N.WellFormed Γ → N.Typ Γ (P.expand code) classifier
  typed Γ wf = T.typed wf (C.typed Γ wf)
  normal : N.Term n
  normal = R.lam (R.U d) (R.lam (R.U e) (R.pi (R.var (fsuc fzero)) (R.var (fsuc fzero))))
  forward : R.Steps (P.expand (code {n})) normal
  forward = R.steps-trans T.forward
    (R.steps-trans (R.steps-lam R.done (R.steps-lam R.done
      (R.steps-app (R.steps-app (Read.rename-steps fsuc (Read.rename-steps fsuc C.forward)) R.done) R.done)))
      (R.rounds-sound 2 _))

  closed-code : At.Theory.Code
  closed-code = P.closed code
  closed-typed : N.Typ N.empty (At.Theory.expand closed-code) classifier
  closed-typed = subst (λ t → N.Typ N.empty t classifier) (sym (P.closed-agrees code))
    (typed N.empty N.wf-empty)
  closed-forward : R.Steps (At.Theory.expand closed-code) normal
  closed-forward = subst (λ t → R.Steps t normal) (sym (P.closed-agrees code)) forward
  literal : At.Theory.Derivation normal classifier
  literal = At.Theory.subject-reduction
    (At.Theory.native-exact closed-code closed-typed (At.Theory.atom-rule (At.K12 d e (max (suc d) e))))
    closed-forward
