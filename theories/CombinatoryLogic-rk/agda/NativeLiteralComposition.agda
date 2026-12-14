{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralComposition where

open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
open import FiniteSyntax using (Fin; fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralProgramSubstitution as Action
import NativeLiteralConstantDomain as CD
import NativeLiteralCatalogue as At
import NativeTyping as N
import NativeAlgebra as A
import NativeSubstitution as Sub
import NativeLeibniz as L
import NativeConfluence as Conf
import BoundedReduction as R

-- The argument function is deliberately left unapplied.
operator : ∀ {n} (a d e : Nat) → P.Code n → P.Code n → P.Code n → P.Code n → P.Code n
operator a d e A D E f =
  P.apply (P.apply (P.apply (P.apply (P.atom (At.S1 a d e zero)) A)
    (P.constant a zero A (P.universe d) D))
    (P.constant a (suc d) A (P.arrow d zero D (P.universe e))
      (P.constant d zero D (P.universe e) E)))
    (P.constant a (max (suc d) e) A (P.arrow d e D E) f)

module Template (a d e : Nat) where
  private
    v0 : N.Term 3
    v0 = R.var fzero
    v1 : N.Term 3
    v1 = R.var (fsuc fzero)
    Γ₁ = N.extend N.empty (R.U a)
    Γ₂ = N.extend Γ₁ (R.U d)
    Γ₃ = N.extend Γ₂ (R.U e)
  Γ : N.Context 4
  Γ = N.extend Γ₃ (L.arrow v1 v0)
  wf : N.WellFormed Γ
  wf = N.wf-extend (N.wf-extend (N.wf-extend (N.wf-extend N.wf-empty (N.universe a))
    (N.universe d)) (N.universe e)) (L.arrow-sorted (N.lookup-var (fsuc fzero)) (N.lookup-var fzero))

  A D E f : P.Code 4
  A = P.free (fsuc (fsuc (fsuc fzero)))
  D = P.free (fsuc (fsuc fzero))
  E = P.free (fsuc fzero)
  f = P.free fzero
  hA : N.Typ Γ (P.expand A) (R.U a)
  hA = N.lookup-var (fsuc (fsuc (fsuc fzero)))
  hD : N.Typ Γ (P.expand D) (R.U d)
  hD = N.lookup-var (fsuc (fsuc fzero))
  hE : N.Typ Γ (P.expand E) (R.U e)
  hE = N.lookup-var (fsuc fzero)
  hf : N.Typ Γ (P.expand f) (L.arrow (P.expand D) (P.expand E))
  hf = N.lookup-var fzero

  B = P.constant a zero A (P.universe d) D
  F = P.constant d zero D (P.universe e) E
  C = P.constant a (suc d) A (P.arrow d zero D (P.universe e)) F
  ff = P.constant a (max (suc d) e) A (P.arrow d e D E) f
  s = P.atom {n = 4} (At.S1 a d e zero)
  p1 = P.apply s A
  p2 = P.apply p1 B
  p3 = P.apply p2 C
  p4 = P.apply p3 ff

  hB = P.constant-typed {D = A} {E = P.universe d} {t = D} a zero hA (N.universe d) hD
  hF = P.constant-typed {D = D} {E = P.universe e} {t = E} d zero hD (N.universe e) hE
  hC = P.constant-typed {D = A} {E = P.arrow d zero D (P.universe e)} {t = F} a (suc d)
    hA (P.arrow-typed {D = D} {E = P.universe e} d zero hD (N.universe e))
    (N.conversion hF (P.arrow-typed {D = D} {E = P.universe e} d zero hD (N.universe e))
      (N.beta-sym (Conf.steps-beta (P.arrow-forward d zero D (P.universe e)))))
  hff = P.constant-typed {D = A} {E = P.arrow d e D E} {t = f} a (max (suc d) e)
    hA (P.arrow-typed {D = D} {E = E} d e hD hE)
    (N.conversion hf (P.arrow-typed {D = D} {E = E} d e hD hE)
      (N.beta-sym (Conf.steps-beta (P.arrow-forward d e D E))))

  typed : P.Typed Γ p4
  typed = h4
    where
    h0 : P.Typed Γ s
    h0 = At.classifier (At.S1 a d e zero) , At.scheme-typed Γ (At.S1 a d e zero)
    h1 : P.Typed Γ p1
    h1 = P.apply-forward {f = s} {x = A} wf h0 hA R.done N.beta-refl
    h2 : P.Typed Γ p2
    h2 = P.apply-forward {f = p1} {x = B} wf h1 hB (R.rounds-sound 2 (P.expand p1)) (CD.beta-rounds 4 refl)
    h3 : P.Typed Γ p3
    h3 = P.apply-forward {f = p2} {x = C} wf h2 hC (R.rounds-sound 4 (P.expand p2)) (CD.beta-rounds 4 refl)
    h4 : P.Typed Γ p4
    h4 = P.apply-forward {f = p3} {x = ff} wf h3 hff (R.rounds-sound 4 (P.expand p3)) (CD.beta-rounds 4 refl)


  normal : N.Term 4
  normal = R.lam (L.arrow (P.expand A) (P.expand D))
    (R.lam (R.shift (P.expand A)) (R.app (R.var (fsuc (fsuc fzero)))
      (R.app (R.var (fsuc fzero)) (R.var fzero))))
  forward : R.Steps (P.expand p4) normal
  forward = R.rounds-sound 4 (P.expand p4)
  classifier : N.Term 4
  classifier = L.arrow (L.arrow (P.expand A) (P.expand D)) (L.arrow (P.expand A) (P.expand E))
  normal-typed : N.Typ Γ normal classifier
  normal-typed = N.abstraction (L.arrow-sorted hA hD)
    (N.abstraction (Sub.weakening hA)
      (L.arrow-apply (N.lookup-var (fsuc (fsuc fzero)))
        (L.arrow-apply (N.lookup-var (fsuc fzero)) (N.lookup-var fzero))))
  precisely-typed : N.Typ Γ (P.expand p4) classifier
  precisely-typed = P.retype-forward {t = p4} wf typed normal-typed forward


module Instance {n : Nat} (a d e : Nat) (A D E f : P.Code n) where
  module T = Template a d e
  images : Fin 4 → P.Code n
  images i = R.caseFin i f (λ j → R.caseFin j E (λ k → R.caseFin k D (λ l → R.caseFin l A (λ ()))))
  σ : Fin 4 → N.Term n
  σ i = P.expand (images i)
  code : P.Code n
  code = operator a d e A D E f
  code-agrees : Action.replace images T.p4 ≡ code
  code-agrees = refl
  classifier : N.Term n
  classifier = L.arrow (L.arrow (P.expand A) (P.expand D)) (L.arrow (P.expand A) (P.expand E))
  classifier-agrees : R.replace σ T.classifier ≡ classifier
  classifier-agrees = L.arrow-replace σ (L.arrow (P.expand T.A) (P.expand T.D))
    (L.arrow (P.expand T.A) (P.expand T.E))
    ∙ cong₂ L.arrow (L.arrow-replace σ (P.expand T.A) (P.expand T.D))
      (L.arrow-replace σ (P.expand T.A) (P.expand T.E))

  typed : {Γ : N.Context n}
    → N.Typ Γ (P.expand A) (R.U a) → N.Typ Γ (P.expand D) (R.U d)
    → N.Typ Γ (P.expand E) (R.U e) → N.Typ Γ (P.expand f) (L.arrow (P.expand D) (P.expand E))
    → N.Typ Γ (P.expand code) classifier
  typed {Γ} hA hD hE hf = subst (N.Typ Γ (P.expand code)) classifier-agrees
    (Action.typed images valid {t = T.p4} T.precisely-typed)
    where
    valid : Sub.TypedSub T.Γ Γ σ
    valid i = A.fin-cases (λ i → N.Typ Γ (σ i) (R.replace σ (N.lookup T.Γ i))) i
      (subst (N.Typ Γ (P.expand f)) (sym (L.arrow-replace σ (P.expand T.D) (P.expand T.E))) hf)
      (λ j → A.fin-cases (λ j → N.Typ Γ (σ (fsuc j)) (R.replace σ (N.lookup T.Γ (fsuc j)))) j hE
        (λ k → A.fin-cases (λ k → N.Typ Γ (σ (fsuc (fsuc k)))
          (R.replace σ (N.lookup T.Γ (fsuc (fsuc k))))) k hD
          (λ l → A.fin-cases (λ l → N.Typ Γ (σ (fsuc (fsuc (fsuc l))))
            (R.replace σ (N.lookup T.Γ (fsuc (fsuc (fsuc l)))))) l hA (λ ()))))

  result : N.Term n
  result = R.lam (L.arrow (P.expand A) (P.expand D))
    (R.lam (R.shift (P.expand A))
      (R.app (R.shift (R.shift (P.expand f))) (R.app (R.var (fsuc fzero)) (R.var fzero))))
  forward : R.Steps (P.expand code) result
  forward = subst2 R.Steps (Action.expand-replace images T.p4)
    (cong (λ D′ → R.lam D′ (R.lam (R.shift (P.expand A))
      (R.app (R.shift (R.shift (P.expand f))) (R.app (R.var (fsuc fzero)) (R.var fzero)))))
      (L.arrow-replace σ (P.expand T.A) (P.expand T.D)))
    (Action.steps σ T.forward)

  module Applied (g : P.Code n) where
    program : P.Code n
    program = P.apply code g
    program-typed : {Γ : N.Context n}
      → N.Typ Γ (P.expand A) (R.U a) → N.Typ Γ (P.expand D) (R.U d)
      → N.Typ Γ (P.expand E) (R.U e) → N.Typ Γ (P.expand f) (L.arrow (P.expand D) (P.expand E))
      → N.Typ Γ (P.expand g) (L.arrow (P.expand A) (P.expand D))
      → N.Typ Γ (P.expand program) (L.arrow (P.expand A) (P.expand E))
    program-typed hA hD hE hf hg = L.arrow-apply (typed hA hD hE hf) hg
    program-result : N.Term n
    program-result = R.lam (P.expand A)
      (R.app (R.shift (P.expand f)) (R.app (R.shift (P.expand g)) (R.var fzero)))
    program-forward : R.Steps (P.expand program) program-result
    program-forward = R.steps-trans (R.steps-app (forward) R.done)
      (subst (R.Steps _)
        (cong₂ R.lam (A.substitute-shift (P.expand A) (P.expand g))
          (cong (λ h → R.app h (R.app (R.shift (P.expand g)) (R.var fzero)))
            (A.replace-shift (R.single (P.expand g)) (R.shift (P.expand f))
              ∙ cong R.shift (A.substitute-shift (P.expand f) (P.expand g)))))
        (R.next R.beta R.done))
