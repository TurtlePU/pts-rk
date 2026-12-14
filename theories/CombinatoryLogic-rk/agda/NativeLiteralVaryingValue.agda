{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralVaryingValue where

-- A supplied dependent value is constant under a second, varying binder.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
open import FiniteSyntax using (Fin; fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralProgramSubstitution as Action
import NativeLiteralConstantDomain as CD
import NativeLiteralDependentComposition as Dep
import NativeLiteralComposition as Comp
import NativeLiteralPointwise as Point
import NativeLiteralArrow as Arrow
import NativeLiteralVaryingFamily as Vary
import NativeTyping as N
import NativeSubstitution as Sub
import NativeAlgebra as A
import NativeLeibniz as L
import BoundedReduction as R

module Recipe {n : Nat} (a b e : Nat) (A B T t : P.Code n) where
  r = max (suc b) e
  r₂ = suc (max e b)
  k = r₂
  module First = Dep.Instance a zero k A (P.universe e)
    (P.atom (At.K3 e b)) (P.atom (At.K1 e b)) T
  module Class = Comp.Instance.Applied a zero 1 A (P.universe e)
    (P.atom (At.P5 b r₂)) (P.atom (At.K4 e b)) T
  domain = P.constant a zero A (P.universe zero) (P.universe b)
  s = P.atom {n = n} (At.S1 a zero r₂ zero)
  p1 = P.apply s A
  p2 = P.apply p1 domain
  p3 = P.apply p2 Class.program
  p4 = P.apply p3 First.code
  p5 = P.apply p4 B
  module Arrows = Point.Binary a zero zero zero A (P.universe b) (P.universe e)
    (P.universe r) (Arrow.Arrow.code b e) B T
  module C = Vary.Instance a e r A T Arrows.code
  ss = P.atom {n = n} (At.S1 a e r zero)
  q1 = P.apply ss A
  q2 = P.apply q1 T
  q3 = P.apply q2 C.code
  q4 = P.apply q3 p5
  code = P.apply q4 t

module Template (a b e : Nat) where
  private
    Γ₁ = N.extend N.empty (R.U a)
    Γ₂ = N.extend Γ₁ (L.arrow (R.var fzero) (R.U b))
    Γ₃ = N.extend Γ₂ (L.arrow (R.var (fsuc fzero)) (R.U e))
  Γ : N.Context 4
  Γ = N.extend Γ₃ (Dep.family (R.var (fsuc (fsuc fzero))) (R.var fzero))
  wf : N.WellFormed Γ
  wf = N.wf-extend (N.wf-extend (N.wf-extend (N.wf-extend N.wf-empty (N.universe a))
    (L.arrow-sorted (N.lookup-var fzero) (N.universe b)))
    (L.arrow-sorted (N.lookup-var (fsuc fzero)) (N.universe e)))
    (Dep.family-sorted (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var fzero))
  A B T t : P.Code 4
  A = P.free (fsuc (fsuc (fsuc fzero)))
  B = P.free (fsuc (fsuc fzero))
  T = P.free (fsuc fzero)
  t = P.free fzero
  hA : N.Typ Γ (P.expand A) (R.U a)
  hA = N.lookup-var (fsuc (fsuc (fsuc fzero)))
  hB : N.Typ Γ (P.expand B) (L.arrow (P.expand A) (R.U b))
  hB = N.lookup-var (fsuc (fsuc fzero))
  hT : N.Typ Γ (P.expand T) (L.arrow (P.expand A) (R.U e))
  hT = N.lookup-var (fsuc fzero)
  ht : N.Typ Γ (P.expand t) (Dep.family (P.expand A) (P.expand T))
  ht = N.lookup-var fzero
  module Q = Recipe a b e A B T t
  hFirst = Q.First.typed hA (N.universe e) (At.scheme-typed Γ (At.K3 e b))
    (N.conversion (At.scheme-typed Γ (At.K1 e b))
      (Dep.family-sorted (N.universe e) (At.scheme-typed Γ (At.K3 e b))) (CD.beta-rounds 2 refl)) hT
  hClass = Q.Class.program-typed hA (N.universe e) (At.scheme-typed Γ (At.P5 b Q.r₂))
    (At.scheme-typed Γ (At.K4 e b)) hT
  hDomain = P.constant-typed {D = A} {E = P.universe zero} {t = P.universe b}
    a zero hA (N.universe zero) (N.universe b)
  first-typed : P.Typed Γ Q.p5
  first-typed = h5
    where
    h0 : P.Typed Γ Q.s
    h0 = At.classifier (At.S1 a zero Q.r₂ zero) , At.scheme-typed Γ (At.S1 a zero Q.r₂ zero)
    h1 : P.Typed Γ Q.p1
    h1 = P.apply-forward {f = Q.s} {x = A} wf h0 hA R.done N.beta-refl
    h2 : P.Typed Γ Q.p2
    h2 = P.apply-forward {f = Q.p1} {x = Q.domain} wf h1 hDomain (R.rounds-sound 2 (P.expand Q.p1)) (CD.beta-rounds 4 refl)
    h3 : P.Typed Γ Q.p3
    h3 = P.apply-forward {f = Q.p2} {x = Q.Class.program} wf h2 hClass (R.rounds-sound 4 (P.expand Q.p2)) (CD.beta-rounds 8 refl)
    h4 : P.Typed Γ Q.p4
    h4 = P.apply-forward {f = Q.p3} {x = Q.First.code} wf h3 hFirst (R.rounds-sound 8 (P.expand Q.p3)) (CD.beta-rounds 8 refl)
    h5 : P.Typed Γ Q.p5
    h5 = P.apply-forward {f = Q.p4} {x = B} wf h4 hB (R.rounds-sound 8 (P.expand Q.p4)) (CD.beta-rounds 8 refl)
  hArrows = Q.Arrows.typed hA (N.universe b) (N.universe e) (N.universe Q.r)
    (Arrow.Arrow.typed b e Γ wf) hB hT
  hC = Q.C.typed hA hT hArrows
  typed : P.Typed Γ Q.code
  typed = h5
    where
    h0 : P.Typed Γ Q.ss
    h0 = At.classifier (At.S1 a e Q.r zero) , At.scheme-typed Γ (At.S1 a e Q.r zero)
    h1 : P.Typed Γ Q.q1
    h1 = P.apply-forward {f = Q.ss} {x = A} wf h0 hA R.done N.beta-refl
    h2 : P.Typed Γ Q.q2
    h2 = P.apply-forward {f = Q.q1} {x = T} wf h1 hT (R.rounds-sound 2 (P.expand Q.q1)) (CD.beta-rounds 4 refl)
    h3 : P.Typed Γ Q.q3
    h3 = P.apply-forward {f = Q.q2} {x = Q.C.code} wf h2 hC (R.rounds-sound 4 (P.expand Q.q2)) (CD.beta-rounds 16 refl)
    h4 : P.Typed Γ Q.q4
    h4 = P.apply-forward {f = Q.q3} {x = Q.p5} wf h3 (snd first-typed) (R.rounds-sound 16 (P.expand Q.q3)) (CD.beta-rounds 16 refl)
    h5 : P.Typed Γ Q.code
    h5 = P.apply-forward {f = Q.q4} {x = t} wf h4 ht (R.rounds-sound 16 (P.expand Q.q4)) (CD.beta-rounds 16 refl)
  normal : N.Term 4
  normal = R.lam (P.expand A) (R.lam (R.app (R.shift (P.expand B)) (R.var fzero))
    (R.app (R.shift (R.shift (P.expand t))) (R.var (fsuc fzero))))
  classifier : N.Term 4
  classifier = R.pi (P.expand A) (R.pi (R.app (R.shift (P.expand B)) (R.var fzero))
    (R.app (R.shift (R.shift (P.expand T))) (R.var (fsuc fzero))))
  normal-typed : N.Typ Γ normal classifier
  normal-typed = N.abstraction hA (N.abstraction
    (N.application (N.lookup-var (fsuc (fsuc (fsuc fzero)))) (N.lookup-var fzero))
    (N.application (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var (fsuc fzero))))
  forward : R.Steps (P.expand Q.code) normal
  forward = R.rounds-sound 16 (P.expand Q.code)
  precisely-typed : N.Typ Γ (P.expand Q.code) classifier
  precisely-typed = P.retype-forward {t = Q.code} wf typed normal-typed forward

module Instance {n : Nat} (a b e : Nat) (A B T t : P.Code n) where
  module F = Template a b e
  module Q = Recipe a b e A B T t
  images : Fin 4 → P.Code n
  images i = R.caseFin i t (λ j → R.caseFin j T (λ k → R.caseFin k B (λ l → R.caseFin l A (λ ()))))
  σ : Fin 4 → N.Term n
  σ i = P.expand (images i)
  code : P.Code n
  code = Q.code
  classifier : N.Term n
  classifier = R.pi (P.expand A) (R.pi (R.app (R.shift (P.expand B)) (R.var fzero))
    (R.app (R.shift (R.shift (P.expand T))) (R.var (fsuc fzero))))
  typed : {Γ : N.Context n} → N.Typ Γ (P.expand A) (R.U a)
    → N.Typ Γ (P.expand B) (L.arrow (P.expand A) (R.U b))
    → N.Typ Γ (P.expand T) (L.arrow (P.expand A) (R.U e))
    → N.Typ Γ (P.expand t) (Dep.family (P.expand A) (P.expand T))
    → N.Typ Γ (P.expand code) classifier
  typed {Γ} hA hB hT ht = Action.typed images valid {t = F.Q.code} F.precisely-typed
    where
    valid : Sub.TypedSub F.Γ Γ σ
    valid i = A.fin-cases (λ i → N.Typ Γ (σ i) (R.replace σ (N.lookup F.Γ i))) i
      (subst (N.Typ Γ (P.expand t)) (sym (Dep.family-replace σ (P.expand F.A) (P.expand F.T))) ht)
      (λ j → A.fin-cases (λ j → N.Typ Γ (σ (fsuc j)) (R.replace σ (N.lookup F.Γ (fsuc j)))) j
        (subst (N.Typ Γ (P.expand T)) (sym (L.arrow-replace σ (P.expand F.A) (R.U e))) hT)
        (λ k → A.fin-cases (λ k → N.Typ Γ (σ (fsuc (fsuc k))) (R.replace σ (N.lookup F.Γ (fsuc (fsuc k))))) k
          (subst (N.Typ Γ (P.expand B)) (sym (L.arrow-replace σ (P.expand F.A) (R.U b))) hB)
          (λ l → A.fin-cases (λ l → N.Typ Γ (σ (fsuc (fsuc (fsuc l)))) (R.replace σ (N.lookup F.Γ (fsuc (fsuc (fsuc l)))))) l hA (λ ()))))
  normal : N.Term n
  normal = R.lam (P.expand A) (R.lam (R.app (R.shift (P.expand B)) (R.var fzero))
    (R.app (R.shift (R.shift (P.expand t))) (R.var (fsuc fzero))))
  forward : R.Steps (P.expand code) normal
  forward = subst2 R.Steps (Action.expand-replace images F.Q.code) refl (Action.steps σ F.forward)
