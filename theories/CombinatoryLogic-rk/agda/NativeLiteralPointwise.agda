{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralPointwise where

open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
open import FiniteSyntax using (Fin; fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralProgramSubstitution as Action
import NativeLiteralConstantDomain as CD
import NativeLiteralComposition as Comp
import NativeTyping as N
import NativeAlgebra as A
import NativeLeibniz as L
import NativeSubstitution as Sub
import NativeConfluence as Conf
import DependentCombinatoryReadback as Read
import BoundedReduction as R

apply-family : ∀ {n} (a e f : Nat) → P.Code n → P.Code n → P.Code n → P.Code n → P.Code n → P.Code n
apply-family a e f A E F k q =
  P.apply (P.apply (P.apply (P.apply (P.apply (P.atom (At.S1 a e f zero)) A)
    (P.constant a zero A (P.universe e) E))
    (P.constant a (suc e) A (P.arrow e zero E (P.universe f))
      (P.constant e zero E (P.universe f) F))) k) q

module Template (a e f : Nat) where
  private
    Γ₁ = N.extend N.empty (R.U a)
    Γ₂ = N.extend Γ₁ (R.U e)
    Γ₃ = N.extend Γ₂ (R.U f)
    Γ₄ = N.extend Γ₃ (L.arrow (R.var (fsuc (fsuc fzero)))
      (L.arrow (R.var (fsuc fzero)) (R.var fzero)))
  Γ : N.Context 5
  Γ = N.extend Γ₄ (L.arrow (R.var (fsuc (fsuc (fsuc fzero)))) (R.var (fsuc (fsuc fzero))))
  wf : N.WellFormed Γ
  wf = N.wf-extend (N.wf-extend
    (N.wf-extend (N.wf-extend (N.wf-extend N.wf-empty (N.universe a)) (N.universe e)) (N.universe f))
    (L.arrow-sorted (N.lookup-var (fsuc (fsuc fzero)))
      (L.arrow-sorted (N.lookup-var (fsuc fzero)) (N.lookup-var fzero))))
    (L.arrow-sorted (N.lookup-var (fsuc (fsuc (fsuc fzero)))) (N.lookup-var (fsuc (fsuc fzero))))
  A E F k q : P.Code 5
  A = P.free (fsuc (fsuc (fsuc (fsuc fzero))))
  E = P.free (fsuc (fsuc (fsuc fzero)))
  F = P.free (fsuc (fsuc fzero))
  k = P.free (fsuc fzero)
  q = P.free fzero
  hA : N.Typ Γ (P.expand A) (R.U a)
  hA = N.lookup-var (fsuc (fsuc (fsuc (fsuc fzero))))
  hE : N.Typ Γ (P.expand E) (R.U e)
  hE = N.lookup-var (fsuc (fsuc (fsuc fzero)))
  hF : N.Typ Γ (P.expand F) (R.U f)
  hF = N.lookup-var (fsuc (fsuc fzero))
  hk : N.Typ Γ (P.expand k) (L.arrow (P.expand A) (L.arrow (P.expand E) (P.expand F)))
  hk = N.lookup-var (fsuc fzero)
  hq : N.Typ Γ (P.expand q) (L.arrow (P.expand A) (P.expand E))
  hq = N.lookup-var fzero
  B = P.constant a zero A (P.universe e) E
  C = P.constant a (suc e) A (P.arrow e zero E (P.universe f))
    (P.constant e zero E (P.universe f) F)
  s = P.atom {n = 5} (At.S1 a e f zero)
  p1 = P.apply s A
  p2 = P.apply p1 B
  p3 = P.apply p2 C
  p4 = P.apply p3 k
  code = P.apply p4 q
  hB = P.constant-typed {D = A} {E = P.universe e} {t = E} a zero hA (N.universe e) hE
  hC = P.constant-typed {D = A} {E = P.arrow e zero E (P.universe f)}
    {t = P.constant e zero E (P.universe f) F} a (suc e)
    hA (P.arrow-typed {D = E} {E = P.universe f} e zero hE (N.universe f))
    (N.conversion (P.constant-typed {D = E} {E = P.universe f} {t = F} e zero hE (N.universe f) hF)
      (P.arrow-typed {D = E} {E = P.universe f} e zero hE (N.universe f))
      (N.beta-sym (Conf.steps-beta (P.arrow-forward e zero E (P.universe f)))))
  typed : P.Typed Γ code
  typed = h5
    where
    h0 : P.Typed Γ s
    h0 = At.classifier (At.S1 a e f zero) , At.scheme-typed Γ (At.S1 a e f zero)
    h1 : P.Typed Γ p1
    h1 = P.apply-forward {f = s} {x = A} wf h0 hA R.done N.beta-refl
    h2 : P.Typed Γ p2
    h2 = P.apply-forward {f = p1} {x = B} wf h1 hB (R.rounds-sound 2 (P.expand p1)) (CD.beta-rounds 4 refl)
    h3 : P.Typed Γ p3
    h3 = P.apply-forward {f = p2} {x = C} wf h2 hC (R.rounds-sound 4 (P.expand p2)) (CD.beta-rounds 4 refl)
    h4 : P.Typed Γ p4
    h4 = P.apply-forward {f = p3} {x = k} wf h3 hk (R.rounds-sound 4 (P.expand p3)) (CD.beta-rounds 4 refl)
    h5 : P.Typed Γ code
    h5 = P.apply-forward {f = p4} {x = q} wf h4 hq (R.rounds-sound 4 (P.expand p4)) (CD.beta-rounds 4 refl)
  normal : N.Term 5
  normal = R.lam (P.expand A) (R.app (R.app (R.var (fsuc (fsuc fzero))) (R.var fzero))
    (R.app (R.var (fsuc fzero)) (R.var fzero)))
  forward : R.Steps (P.expand code) normal
  forward = R.rounds-sound 4 (P.expand code)
  classifier = L.arrow (P.expand A) (P.expand F)
  normal-typed : N.Typ Γ normal classifier
  normal-typed = N.abstraction hA (L.arrow-apply (L.arrow-apply (N.lookup-var (fsuc (fsuc fzero)))
    (N.lookup-var fzero)) (L.arrow-apply (N.lookup-var (fsuc fzero)) (N.lookup-var fzero)))
  precisely-typed : N.Typ Γ (P.expand code) classifier
  precisely-typed = P.retype-forward {t = code} wf typed normal-typed forward

module Apply {n : Nat} (a e f : Nat) (A E F k q : P.Code n) where
  module T = Template a e f
  images : Fin 5 → P.Code n
  images i = R.caseFin i q (λ j → R.caseFin j k (λ l → R.caseFin l F
    (λ m → R.caseFin m E (λ o → R.caseFin o A (λ ())))))
  σ : Fin 5 → N.Term n
  σ i = P.expand (images i)
  code : P.Code n
  code = apply-family a e f A E F k q
  typed : {Γ : N.Context n} → N.Typ Γ (P.expand A) (R.U a)
    → N.Typ Γ (P.expand E) (R.U e) → N.Typ Γ (P.expand F) (R.U f)
    → N.Typ Γ (P.expand k) (L.arrow (P.expand A) (L.arrow (P.expand E) (P.expand F)))
    → N.Typ Γ (P.expand q) (L.arrow (P.expand A) (P.expand E))
    → N.Typ Γ (P.expand code) (L.arrow (P.expand A) (P.expand F))
  typed {Γ} hA hE hF hk hq = subst (N.Typ Γ (P.expand code))
    (L.arrow-replace σ (P.expand T.A) (P.expand T.F))
    (Action.typed images valid {t = T.code} T.precisely-typed)
    where
    valid : Sub.TypedSub T.Γ Γ σ
    valid i = A.fin-cases (λ i → N.Typ Γ (σ i) (R.replace σ (N.lookup T.Γ i))) i
      (subst (N.Typ Γ (P.expand q)) (sym (L.arrow-replace σ (P.expand T.A) (P.expand T.E))) hq)
      (λ j → A.fin-cases (λ j → N.Typ Γ (σ (fsuc j)) (R.replace σ (N.lookup T.Γ (fsuc j)))) j
        (subst (N.Typ Γ (P.expand k)) (sym (L.arrow-replace σ (P.expand T.A)
          (L.arrow (P.expand T.E) (P.expand T.F))
          ∙ cong (L.arrow (P.expand A)) (L.arrow-replace σ (P.expand T.E) (P.expand T.F)))) hk)
        (λ l → A.fin-cases (λ l → N.Typ Γ (σ (fsuc (fsuc l)))
          (R.replace σ (N.lookup T.Γ (fsuc (fsuc l))))) l hF
          (λ m → A.fin-cases (λ m → N.Typ Γ (σ (fsuc (fsuc (fsuc m))))
            (R.replace σ (N.lookup T.Γ (fsuc (fsuc (fsuc m)))))) m hE
            (λ o → A.fin-cases (λ o → N.Typ Γ (σ (fsuc (fsuc (fsuc (fsuc o)))))
              (R.replace σ (N.lookup T.Γ (fsuc (fsuc (fsuc (fsuc o))))))) o hA (λ ())))))
  normal : N.Term n
  normal = R.lam (P.expand A) (R.app (R.app (R.shift (P.expand k)) (R.var fzero))
    (R.app (R.shift (P.expand q)) (R.var fzero)))
  forward : R.Steps (P.expand code) normal
  forward = subst2 R.Steps (Action.expand-replace images T.code) refl (Action.steps σ T.forward)

module Binary {n : Nat} (a d e f : Nat) (A D E F h p q : P.Code n) where
  EF : P.Code n
  EF = P.arrow e f E F
  module C = Comp.Instance.Applied a d (max (suc e) f) A D EF h p
  module S = Apply a e f A E F C.program q
  code : P.Code n
  code = S.code
  typed : {Γ : N.Context n}
    → N.Typ Γ (P.expand A) (R.U a) → N.Typ Γ (P.expand D) (R.U d)
    → N.Typ Γ (P.expand E) (R.U e) → N.Typ Γ (P.expand F) (R.U f)
    → N.Typ Γ (P.expand h) (L.arrow (P.expand D) (L.arrow (P.expand E) (P.expand F)))
    → N.Typ Γ (P.expand p) (L.arrow (P.expand A) (P.expand D))
    → N.Typ Γ (P.expand q) (L.arrow (P.expand A) (P.expand E))
    → N.Typ Γ (P.expand code) (L.arrow (P.expand A) (P.expand F))
  typed {Γ} hA hD hE hF hh hp hq = S.typed hA hE hF composed hq
    where
    hEF : N.Typ Γ (P.expand EF) (R.U (max (suc e) f))
    hEF = P.arrow-typed {D = E} {E = F} e f hE hF
    converted : N.Typ Γ (P.expand h) (L.arrow (P.expand D) (P.expand EF))
    converted = N.conversion hh (L.arrow-sorted hD hEF)
      (N.beta-sym (Conf.steps-beta (R.steps-pi R.done
        (Read.rename-steps fsuc (P.arrow-forward e f E F)))))
    composed : N.Typ Γ (P.expand C.program) (L.arrow (P.expand A) (L.arrow (P.expand E) (P.expand F)))
    composed = N.conversion (C.program-typed hA hD hEF converted hp)
      (L.arrow-sorted hA (L.arrow-sorted hE hF))
      (Conf.steps-beta (R.steps-pi R.done (Read.rename-steps fsuc (P.arrow-forward e f E F))))
  normal : N.Term n
  normal = R.lam (P.expand A)
    (R.app (R.app (R.shift (P.expand h)) (R.app (R.shift (P.expand p)) (R.var fzero)))
      (R.app (R.shift (P.expand q)) (R.var fzero)))
  forward : R.Steps (P.expand code) normal
  forward = R.steps-trans S.forward
    (R.steps-lam R.done (R.steps-app (P.opened-forward C.program-forward) R.done))
