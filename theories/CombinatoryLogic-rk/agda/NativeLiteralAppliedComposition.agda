{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralAppliedComposition where

-- Apply the varying composition operator to a varying argument family.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
open import FiniteSyntax using (Fin; fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralProgramSubstitution as Action
import NativeLiteralConstantDomain as CD
import NativeLiteralArrow as Arrow
import NativeLiteralVaryingComposition as VC
import NativeLiteralVaryingFamily as VF
import NativeTyping as N
import NativeAlgebra as A
import NativeLeibniz as L
import NativeSubstitution as Sub
import BoundedReduction as R

module Recipe {n : Nat} (u a d e : Nat) (X A D E f g : P.Code n) where
  module V = VC.Instance u a d e X A D E f
  module Q = VC.Recipe u a d e X A D E f
  module Classifier = VF.Instance u Q.rAD Q.rAE X Q.ArrowAD.code Q.ArrowAE.code
  s = P.atom {n = n} (At.S1 u Q.rAD Q.rAE zero)
  p1 = P.apply s X
  p2 = P.apply p1 Q.ArrowAD.code
  p3 = P.apply p2 Classifier.code
  p4 = P.apply p3 V.code
  code = P.apply p4 g

module Template (u a d e : Nat) where
  private module Base = VC.Template u a d e
  Γ : N.Context 6
  Γ = N.extend Base.Γ (VC.input (P.expand Base.X) (P.expand Base.A) (P.expand Base.D))
  wf : N.WellFormed Γ
  wf = N.wf-extend Base.wf (VC.input-sorted Base.hX Base.hA Base.hD)
  X A D E f g : P.Code 6
  X = P.free (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
  A = P.free (fsuc (fsuc (fsuc (fsuc fzero))))
  D = P.free (fsuc (fsuc (fsuc fzero)))
  E = P.free (fsuc (fsuc fzero))
  f = P.free (fsuc fzero)
  g = P.free fzero
  hX : N.Typ Γ (P.expand X) (R.U u)
  hX = N.lookup-var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
  hA : N.Typ Γ (P.expand A) (L.arrow (P.expand X) (R.U a))
  hA = N.lookup-var (fsuc (fsuc (fsuc (fsuc fzero))))
  hD : N.Typ Γ (P.expand D) (L.arrow (P.expand X) (R.U d))
  hD = N.lookup-var (fsuc (fsuc (fsuc fzero)))
  hE : N.Typ Γ (P.expand E) (L.arrow (P.expand X) (R.U e))
  hE = N.lookup-var (fsuc (fsuc fzero))
  hf : N.Typ Γ (P.expand f) (VC.input (P.expand X) (P.expand D) (P.expand E))
  hf = N.lookup-var (fsuc fzero)
  hg : N.Typ Γ (P.expand g) (VC.input (P.expand X) (P.expand A) (P.expand D))
  hg = N.lookup-var fzero
  module Q = Recipe u a d e X A D E f g
  hAD = Q.Q.ArrowAD.typed hX (N.universe a) (N.universe d) (N.universe Q.Q.rAD)
    (Arrow.Arrow.typed a d Γ wf) hA hD
  hAE = Q.Q.ArrowAE.typed hX (N.universe a) (N.universe e) (N.universe Q.Q.rAE)
    (Arrow.Arrow.typed a e Γ wf) hA hE
  hC = Q.Classifier.typed hX hAD hAE
  hV = Q.V.typed hX hA hD hE hf
  typed : P.Typed Γ Q.code
  typed = h5
    where
    h0 : P.Typed Γ Q.s
    h0 = At.classifier (At.S1 u Q.Q.rAD Q.Q.rAE zero) , At.scheme-typed Γ (At.S1 u Q.Q.rAD Q.Q.rAE zero)
    h1 : P.Typed Γ Q.p1
    h1 = P.apply-forward {f = Q.s} {x = X} wf h0 hX R.done N.beta-refl
    h2 : P.Typed Γ Q.p2
    h2 = P.apply-forward {f = Q.p1} {x = Q.Q.ArrowAD.code} wf h1 hAD
      (R.rounds-sound 2 (P.expand Q.p1)) (CD.beta-rounds 64 refl)
    h3 : P.Typed Γ Q.p3
    h3 = P.apply-forward {f = Q.p2} {x = Q.Classifier.code} wf h2 hC
      (R.rounds-sound 64 (P.expand Q.p2)) (CD.beta-rounds 64 refl)
    h4 : P.Typed Γ Q.p4
    h4 = P.apply-forward {f = Q.p3} {x = Q.V.code} wf h3 hV
      (R.rounds-sound 64 (P.expand Q.p3)) (CD.beta-rounds 64 refl)
    h5 : P.Typed Γ Q.code
    h5 = P.apply-forward {f = Q.p4} {x = g} wf h4 hg
      (R.rounds-sound 64 (P.expand Q.p4)) (CD.beta-rounds 64 refl)
  normal : N.Term 6
  normal = R.lam (P.expand X) (R.lam (R.app (R.shift (P.expand A)) (R.var fzero))
    (R.app (R.app (R.shift (R.shift (P.expand f))) (R.var (fsuc fzero)))
      (R.app (R.app (R.shift (R.shift (P.expand g))) (R.var (fsuc fzero))) (R.var fzero))))
  classifier = VC.input (P.expand X) (P.expand A) (P.expand E)
  normal-typed : N.Typ Γ normal classifier
  normal-typed = N.abstraction hX
    (N.abstraction (N.application (N.lookup-var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (N.lookup-var fzero))
      (L.arrow-apply (N.application (N.lookup-var (fsuc (fsuc (fsuc fzero)))) (N.lookup-var (fsuc fzero)))
        (L.arrow-apply (N.application (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var (fsuc fzero))) (N.lookup-var fzero))))
  forward : R.Steps (P.expand Q.code) normal
  forward = R.rounds-sound 64 (P.expand Q.code)
  precisely-typed : N.Typ Γ (P.expand Q.code) classifier
  precisely-typed = P.retype-forward {t = Q.code} wf typed normal-typed forward

module Instance {n : Nat} (u a d e : Nat) (X A D E f g : P.Code n) where
  module T = Template u a d e
  module Q = Recipe u a d e X A D E f g
  code : P.Code n
  code = Q.code
  images : Fin 6 → P.Code n
  images = (λ i → R.caseFin i g (λ j → R.caseFin j f (λ k → R.caseFin k E (λ l → R.caseFin l D (λ m → R.caseFin m A (λ o → R.caseFin o X (λ ())))))))
  σ : Fin 6 → N.Term n
  σ i = P.expand (images i)
  classifier = VC.input (P.expand X) (P.expand A) (P.expand E)
  typed : {Γ : N.Context n}
    → N.Typ Γ (P.expand X) (R.U u) → N.Typ Γ (P.expand A) (L.arrow (P.expand X) (R.U a))
    → N.Typ Γ (P.expand D) (L.arrow (P.expand X) (R.U d))
    → N.Typ Γ (P.expand E) (L.arrow (P.expand X) (R.U e))
    → N.Typ Γ (P.expand f) (VC.input (P.expand X) (P.expand D) (P.expand E))
    → N.Typ Γ (P.expand g) (VC.input (P.expand X) (P.expand A) (P.expand D))
    → N.Typ Γ (P.expand code) classifier
  typed {Γ} hX hA hD hE hf hg = subst (N.Typ Γ (P.expand code))
    (VC.input-replace σ (P.expand T.X) (P.expand T.A) (P.expand T.E))
    (Action.typed images valid {t = T.Q.code} T.precisely-typed)
    where
    valid : Sub.TypedSub T.Γ Γ σ
    valid = (λ i → A.fin-cases (λ i → N.Typ Γ (σ i) (R.replace σ (N.lookup T.Γ i))) i
      (subst (N.Typ Γ (P.expand g)) (sym (VC.input-replace σ (P.expand T.X) (P.expand T.A) (P.expand T.D))) hg) (λ j → A.fin-cases (λ j → N.Typ Γ (σ (fsuc j)) (R.replace σ (N.lookup T.Γ (fsuc j)))) j
      (subst (N.Typ Γ (P.expand f)) (sym (VC.input-replace σ (P.expand T.X) (P.expand T.D) (P.expand T.E))) hf) (λ k → A.fin-cases (λ k → N.Typ Γ (σ (fsuc (fsuc k))) (R.replace σ (N.lookup T.Γ (fsuc (fsuc k))))) k
      (subst (N.Typ Γ (P.expand E)) (sym (L.arrow-replace σ (P.expand T.X) (R.U e))) hE) (λ l → A.fin-cases (λ l → N.Typ Γ (σ (fsuc (fsuc (fsuc l)))) (R.replace σ (N.lookup T.Γ (fsuc (fsuc (fsuc l)))))) l
      (subst (N.Typ Γ (P.expand D)) (sym (L.arrow-replace σ (P.expand T.X) (R.U d))) hD) (λ m → A.fin-cases (λ m → N.Typ Γ (σ (fsuc (fsuc (fsuc (fsuc m))))) (R.replace σ (N.lookup T.Γ (fsuc (fsuc (fsuc (fsuc m))))))) m
      (subst (N.Typ Γ (P.expand A)) (sym (L.arrow-replace σ (P.expand T.X) (R.U a))) hA) (λ o → A.fin-cases (λ o → N.Typ Γ (σ (fsuc (fsuc (fsuc (fsuc (fsuc o)))))) (R.replace σ (N.lookup T.Γ (fsuc (fsuc (fsuc (fsuc (fsuc o)))))))) o
      hX (λ ())))))))
  normal : N.Term n
  normal = R.lam (P.expand X) (R.lam (R.app (R.shift (P.expand A)) (R.var fzero))
    (R.app (R.app (R.shift (R.shift (P.expand f))) (R.var (fsuc fzero)))
      (R.app (R.app (R.shift (R.shift (P.expand g))) (R.var (fsuc fzero))) (R.var fzero))))
  forward : R.Steps (P.expand code) normal
  forward = subst2 R.Steps (Action.expand-replace images T.Q.code) refl (Action.steps σ T.forward)
