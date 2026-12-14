{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralDependentVaryingApply where

open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueBasis as Basis
import CatalogueStages as St
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralProgramSubstitution as Action
import NativeLiteralConstantDomain as CD
import NativeLiteralArrow as Arrow
import NativeLiteralComposition as Comp
import NativeLiteralDependentComposition as Dep
import NativeLiteralPointwise as W
import NativeLiteralVaryingFamily as VF
import NativeLiteralVaryingValue as VV
import NativeLiteralProductFamily as PF
import NativeTyping as N
import NativeAlgebra as A
import NativeLeibniz as L
import NativeSubstitution as Sub
import BoundedReduction as R

import NativeLiteralDependentVaryingComposition as DVC
import NativeLiteralVaryingComposition as VC
import NativeLiteralDependentVaryingFamily as CF
import NativeLiteralDependentApply as DA
import NativeLiteralSClassifierFamilies as Families
import NativeConfluence as Conf
import DependentCombinatoryReadback as Read
output : ∀ {n} → N.Term n → N.Term n → N.Term n → N.Term n → N.Term n
output X A E g = R.pi X (R.pi (R.app (R.shift A) (R.var fzero))
  (R.app (R.app (R.shift (R.shift E)) (R.var (fsuc fzero)))
    (R.app (R.app (R.shift (R.shift g)) (R.var (fsuc fzero))) (R.var fzero))))
output-replace : ∀ {m n} (σ : Fin m → N.Term n) X A E g
  → R.replace σ (output X A E g) ≡ output (R.replace σ X) (R.replace σ A) (R.replace σ E) (R.replace σ g)
output-replace σ X A E g = cong (R.pi (R.replace σ X))
  (cong₂ R.pi (cong (λ z → R.app z (R.var fzero)) (A.replace-shift σ A))
    (cong₂ R.app
      (cong (λ z → R.app z (R.var (fsuc fzero)))
        (A.replace-shift (R.liftSubstitution σ) (R.shift E) ∙ cong R.shift (A.replace-shift σ E)))
      (cong (λ z → R.app (R.app z (R.var (fsuc fzero))) (R.var fzero))
        (A.replace-shift (R.liftSubstitution σ) (R.shift g) ∙ cong R.shift (A.replace-shift σ g)))))

function-forward : ∀ {n} {X A D E B C : N.Term n}
  → R.Steps (R.app (R.shift B) (R.var fzero))
      (L.arrow (R.app (R.shift A) (R.var fzero)) (R.app (R.shift D) (R.var fzero)))
  → R.Steps C (CF.family-normal X A D E)
  → R.Steps (DA.function X B C) (DVC.output X A D E)
function-forward q p = R.steps-pi R.done (R.steps-pi q (P.opened-forward (P.opened-forward p)))

abstract
  retype-function : ∀ {n u b c} {Γ : N.Context n} {X B C F T : N.Term n}
    → N.Typ Γ F T → N.Typ Γ X (R.U u) → N.Typ Γ B (L.arrow X (R.U b))
    → N.Typ Γ C (DVC.families X B c)
    → R.Steps (DVC.input X B C) T
    → N.Typ Γ F (DVC.input X B C)
  retype-function hF hX hB hC p = N.conversion hF (DVC.input-sorted hX hB hC)
    (N.beta-sym (Conf.steps-beta p))

abstract
  operator-forward : ∀ {n} {F X : N.Term n} {G : N.Term (suc n)} {body : N.Term (suc (suc n))}
    (argument : N.Term (suc n)) → R.Steps F (R.lam X (R.lam G body))
    → R.Steps (R.lam X (R.app (R.app (R.shift F) (R.var fzero)) argument))
        (R.lam X (R.substitute body argument))
  operator-forward argument p = R.steps-lam R.done
    (R.steps-trans (R.steps-app (P.opened-forward p) R.done) (R.next R.beta R.done))

module Recipe {n : Nat} (u a d e : Nat) (X A D E f g : P.Code n) where
  rAD = max (suc a) d
  rAE = max (suc a) e
  gdomain : P.Code n
  gdomain = W.Binary.code u zero zero zero X (P.universe a) (P.universe d)
    (P.universe rAD) (Arrow.Arrow.code a d) A D
  classifier-code : P.Code n
  classifier-code = CF.Family.code u a d e X A D E f
  function-code : P.Code n
  function-code = DVC.Instance.code u a d e X A D E f
  s = P.atom {n = n} (At.S1 u rAD rAE zero)
  p1 = P.apply s X
  p2 = P.apply p1 gdomain
  p3 = P.apply p2 classifier-code
  p4 = P.apply p3 function-code
  code = P.apply p4 g

module Template (u a d e : Nat) where
  module T = DVC.Template u a d e
  Γ : N.Context 6
  Γ = N.extend T.Γ (VC.input (P.expand T.X) (P.expand T.A) (P.expand T.D))
  wf : N.WellFormed Γ
  wf = N.wf-extend T.wf (VC.input-sorted T.hX T.hA T.hD)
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
  hE : N.Typ Γ (P.expand E) (DVC.families (P.expand X) (P.expand D) e)
  hE = N.lookup-var (fsuc (fsuc fzero))
  hf : N.Typ Γ (P.expand f) (DVC.input (P.expand X) (P.expand D) (P.expand E))
  hf = N.lookup-var (fsuc fzero)
  hg : N.Typ Γ (P.expand g) (VC.input (P.expand X) (P.expand A) (P.expand D))
  hg = N.lookup-var fzero
  module Q = Recipe u a d e X A D E f g
  hGdomain = W.Binary.typed u zero zero zero X (P.universe a) (P.universe d)
    (P.universe Q.rAD) (Arrow.Arrow.code a d) A D {Γ = Γ} hX (N.universe a) (N.universe d) (N.universe Q.rAD)
    (Arrow.Arrow.typed a d Γ wf) hA hD
  hClassifier = CF.Family.typed u a d e X A D E f {Γ = Γ} hX hA hD hE hf
  hFunction = DVC.Instance.typed u a d e X A D E f {Γ = Γ} hX hA hD hE hf
  module Applied = DA.Instance u Q.rAD Q.rAE X Q.gdomain Q.classifier-code Q.function-code g
  domain-forward : R.Steps (R.app (R.shift (P.expand Q.gdomain)) (R.var fzero))
    (L.arrow (R.app (R.shift (P.expand A)) (R.var fzero)) (R.app (R.shift (P.expand D)) (R.var fzero)))
  domain-forward = R.steps-trans (P.opened-forward (W.Binary.forward u zero zero zero X (P.universe a) (P.universe d)
      (P.universe Q.rAD) (Arrow.Arrow.code a d) A D))
    (Families.arrow-applied-forward a d (R.app (R.shift (P.expand A)) (R.var fzero))
      (R.app (R.shift (P.expand D)) (R.var fzero)))
  function-type-forward : R.Steps
    (DA.function (P.expand X) (P.expand Q.gdomain) (P.expand Q.classifier-code))
    (DVC.output (P.expand X) (P.expand A) (P.expand D) (P.expand E))
  function-type-forward = function-forward
    {X = P.expand X} {A = P.expand A} {D = P.expand D} {E = P.expand E}
    {B = P.expand Q.gdomain} {C = P.expand Q.classifier-code}
    domain-forward (CF.Family.forward u a d e X A D E f)
  hClassifier′ : N.Typ Γ (P.expand Q.classifier-code)
    (DA.binary-sort (P.expand X) (P.expand Q.gdomain) Q.rAE)
  hClassifier′ = N.conversion hClassifier
    (N.product hX (N.product (L.arrow-apply (L.weaken-arrow hGdomain) (N.lookup-var fzero)) (N.universe Q.rAE)))
    (A.beta-pi N.beta-refl (A.beta-pi (N.beta-sym (Conf.steps-beta domain-forward)) N.beta-refl))
  hFunction′ : N.Typ Γ (P.expand Q.function-code)
    (DA.function (P.expand X) (P.expand Q.gdomain) (P.expand Q.classifier-code))
  hFunction′ = retype-function {u = u} {b = Q.rAD} {c = Q.rAE} {Γ = Γ}
    {X = P.expand X} {B = P.expand Q.gdomain} {C = P.expand Q.classifier-code}
    {F = P.expand Q.function-code} {T = DVC.output (P.expand X) (P.expand A) (P.expand D) (P.expand E)}
    hFunction hX hGdomain hClassifier′ function-type-forward
  hg′ : N.Typ Γ (P.expand g) (DA.family (P.expand X) (P.expand Q.gdomain))
  hg′ = N.conversion hg (Dep.family-sorted hX hGdomain) (A.beta-pi N.beta-refl (N.beta-sym (Conf.steps-beta domain-forward)))
  typed : P.Typed Γ Q.code
  typed = _ , Applied.typed hX hGdomain hClassifier′ hFunction′ hg′
  normal : N.Term 6
  normal = R.lam (P.expand X) (R.lam (R.app (R.shift (P.expand A)) (R.var fzero))
    (R.app (R.app (R.shift (R.shift (P.expand f))) (R.var (fsuc fzero)))
      (R.app (R.app (R.shift (R.shift (P.expand g))) (R.var (fsuc fzero))) (R.var fzero))))
  classifier = output (P.expand X) (P.expand A) (P.expand E) (P.expand g)
  normal-typed : N.Typ Γ normal classifier
  normal-typed = N.abstraction hX
    (N.abstraction (N.application (N.lookup-var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (N.lookup-var fzero))
      (N.application (N.application (N.lookup-var (fsuc (fsuc (fsuc fzero)))) (N.lookup-var (fsuc fzero)))
        (L.arrow-apply (N.application (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var (fsuc fzero))) (N.lookup-var fzero))))
  forward : R.Steps (P.expand Q.code) normal
  forward = R.steps-trans Applied.forward
    (operator-forward {F = P.expand Q.function-code} {X = P.expand X}
      {G = L.arrow (R.app (R.shift (P.expand A)) (R.var fzero)) (R.app (R.shift (P.expand D)) (R.var fzero))}
      {body = R.lam (R.app (R.shift (R.shift (P.expand A))) (R.var (fsuc fzero)))
        (R.app (R.app (R.shift (R.shift (R.shift (P.expand f)))) (R.var (fsuc (fsuc fzero))))
          (R.app (R.var (fsuc fzero)) (R.var fzero)))}
      (R.app (R.shift (P.expand g)) (R.var fzero))
      (DVC.Instance.forward u a d e X A D E f))
  precisely-typed : N.Typ Γ (P.expand Q.code) classifier
  precisely-typed = P.retype-forward {t = Q.code} wf typed normal-typed forward

module Instance {n : Nat} (u a d e : Nat) (X A D E f g : P.Code n) where
  module T = Template u a d e
  module Q = Recipe u a d e X A D E f g
  code = Q.code
  images : Fin 6 → P.Code n
  images i = R.caseFin i g (λ j → R.caseFin j f (λ k → R.caseFin k E
    (λ l → R.caseFin l D (λ m → R.caseFin m A (λ z → R.caseFin z X (λ ()))))))
  σ : Fin 6 → N.Term n
  σ i = P.expand (images i)
  classifier = output (P.expand X) (P.expand A) (P.expand E) (P.expand g)
  typed : {Γ : N.Context n}
    → N.Typ Γ (P.expand X) (R.U u) → N.Typ Γ (P.expand A) (L.arrow (P.expand X) (R.U a))
    → N.Typ Γ (P.expand D) (L.arrow (P.expand X) (R.U d))
    → N.Typ Γ (P.expand E) (DVC.families (P.expand X) (P.expand D) e)
    → N.Typ Γ (P.expand f) (DVC.input (P.expand X) (P.expand D) (P.expand E))
    → N.Typ Γ (P.expand g) (VC.input (P.expand X) (P.expand A) (P.expand D))
    → N.Typ Γ (P.expand code) classifier
  typed {Γ} hX hA hD hE hf hg = subst (N.Typ Γ (P.expand code))
    (output-replace σ (P.expand T.X) (P.expand T.A) (P.expand T.E) (P.expand T.g))
    (Action.typed images valid {t = T.Q.code} T.precisely-typed)
    where
    valid : Sub.TypedSub T.Γ Γ σ
    valid i = A.fin-cases (λ i → N.Typ Γ (σ (i)) (R.replace σ (N.lookup T.Γ (i)))) i
      (subst (N.Typ Γ (P.expand g)) (sym (VC.input-replace σ (P.expand T.X) (P.expand T.A) (P.expand T.D))) hg)
      (λ j → A.fin-cases (λ j → N.Typ Γ (σ (fsuc (j))) (R.replace σ (N.lookup T.Γ (fsuc (j))))) j
        (subst (N.Typ Γ (P.expand f)) (sym (DVC.input-replace σ (P.expand T.X) (P.expand T.D) (P.expand T.E))) hf)
        (λ k → A.fin-cases (λ k → N.Typ Γ (σ (fsuc (fsuc (k)))) (R.replace σ (N.lookup T.Γ (fsuc (fsuc (k)))))) k
          (subst (N.Typ Γ (P.expand E)) (sym (DVC.families-replace σ (P.expand T.X) (P.expand T.D) e)) hE)
          (λ l → A.fin-cases (λ l → N.Typ Γ (σ (fsuc (fsuc (fsuc (l))))) (R.replace σ (N.lookup T.Γ (fsuc (fsuc (fsuc (l))))))) l
            (subst (N.Typ Γ (P.expand D)) (sym (L.arrow-replace σ (P.expand T.X) (R.U d))) hD)
            (λ m → A.fin-cases (λ m → N.Typ Γ (σ (fsuc (fsuc (fsuc (fsuc (m)))))) (R.replace σ (N.lookup T.Γ (fsuc (fsuc (fsuc (fsuc (m)))))))) m
              (subst (N.Typ Γ (P.expand A)) (sym (L.arrow-replace σ (P.expand T.X) (R.U a))) hA)
              (λ z → A.fin-cases (λ z → N.Typ Γ (σ (fsuc (fsuc (fsuc (fsuc (fsuc (z))))))) (R.replace σ (N.lookup T.Γ (fsuc (fsuc (fsuc (fsuc (fsuc (z))))))))) z
                hX
                (λ ()))))))
  normal : N.Term n
  normal = R.lam (P.expand X) (R.lam (R.app (R.shift (P.expand A)) (R.var fzero))
    (R.app (R.app (R.shift (R.shift (P.expand f))) (R.var (fsuc fzero)))
      (R.app (R.app (R.shift (R.shift (P.expand g))) (R.var (fsuc fzero))) (R.var fzero))))
  forward : R.Steps (P.expand code) normal
  forward = subst2 R.Steps (Action.expand-replace images T.Q.code) refl (Action.steps σ T.forward)
