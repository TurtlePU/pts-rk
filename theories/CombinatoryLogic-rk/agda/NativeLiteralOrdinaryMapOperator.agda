{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralOrdinaryMapOperator where

-- A closed map operator. Its function argument remains a genuine binder.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralConstantDomain as CD
import NativeLiteralPolymorphicDependentMap as Map
import NativeLiteralArrow as Arrow
import NativeLiteralComposition as Comp
import NativeLiteralSClassifierFamilies as Families
import NativeLiteralAppliedComposition as Apply
import NativeLiteralVaryingComposition as VC
import NativeLiteralDependentComposition as Dep
import NativeLiteralVaryingFamily as VF
import NativeLiteralSProductMetadata as Meta
import NativeTyping as N
import NativeAlgebra as A
import NativeLeibniz as L
import NativeSubstitution as Sub
import NativeConfluence as Conf
import DependentCombinatoryReadback as Read
import BoundedReduction as R

-- This original inhabitant is used solely to instantiate an unused proof
-- parameter of an already checked prefix. It never occurs in the program.
private
  sample : ∀ {n} → Nat → N.Term n
  sample zero = R.U zero
  sample (suc r) = R.pi (sample r) (R.U zero)
  sample-sorted : ∀ {n} (Γ : N.Context n) r → N.Typ Γ (sample r) (R.U r)
  sample-sorted Γ zero = N.universe zero
  sample-sorted Γ (suc r) = N.product (sample-sorted Γ r) (N.universe zero)

private
  abstract
    input-forward : ∀ {n} {X D E : N.Term n} {d e : N.Term (suc n)}
      → R.Steps D (R.lam X d) → R.Steps E (R.lam X e)
      → R.Steps (VC.input X D E) (R.pi X (L.arrow d e))
    input-forward pd pe = R.steps-pi R.done
      (R.steps-pi (P.opened-forward pd) (Read.rename-steps fsuc (P.opened-forward pe)))
    retype-input : ∀ {n u d e} {Γ : N.Context n} {X D E f T}
      → N.Typ Γ X (R.U u) → N.Typ Γ D (L.arrow X (R.U d))
      → N.Typ Γ E (L.arrow X (R.U e)) → N.Typ Γ f T
      → R.Steps (VC.input X D E) T → N.Typ Γ f (VC.input X D E)
    retype-input hX hD hE hf p = N.conversion hf (VC.input-sorted hX hD hE)
      (N.beta-sym (Conf.steps-beta p))

private
  abstract
    arrow-family-forward : (a h e : Nat) (H E : N.Term zero) {body : N.Term 1}
      → R.Steps E (R.lam (R.U a) body)
      → R.Steps
        (R.lam (R.U a) (R.app
          (R.shift (R.app (P.expand (Arrow.Arrow.code h e)) H))
          (R.app (R.shift E) (R.var fzero))))
        (R.lam (R.U a) (L.arrow (R.shift H) body))
    arrow-family-forward a h e H E p = R.steps-lam R.done
      (R.steps-trans (Families.arrow-applied-forward h e (R.shift H)
        (R.app (R.shift E) (R.var fzero)))
        (R.steps-pi R.done (Read.rename-steps fsuc (P.opened-forward p))))
    retype-family : ∀ {n a b} {Γ : N.Context n} {X E f T}
      → N.Typ Γ X (R.U a) → N.Typ Γ E (L.arrow X (R.U b))
      → N.Typ Γ f T → R.Steps (Dep.family X E) T
      → N.Typ Γ f (Dep.family X E)
    retype-family hX hE hf p = N.conversion hf (Dep.family-sorted hX hE)
      (N.beta-sym (Conf.steps-beta p))

private
  abstract
    retype-family-forward : ∀ {n a b} {Γ : N.Context n} {X E f} {B : N.Term (suc n)}
      → N.Typ Γ X (R.U a) → N.Typ Γ E (L.arrow X (R.U b))
      → N.Typ Γ f (R.pi X B) → R.Steps E (R.lam X B)
      → N.Typ Γ f (Dep.family X E)
    retype-family-forward hX hE hf p = retype-family hX hE hf
      (R.steps-pi R.done (P.opened-forward p))

module Build (a b c : Nat) where
  h-rank = 1
  d-rank = max (suc a) h-rank
  e-rank = max (suc (suc a)) (suc a)
  F H : P.Code zero
  F = P.atom (At.P4 b c)
  H = P.atom (At.P5 b c)
  prefix : P.Code zero
  prefix = Map.Recipe.Second.code a b zero F (P.universe zero)
  private
    module T = Map.Template a b zero
    filler : N.Term zero
    filler = R.lam (R.U b) (sample c)
    filler-typed : N.Typ N.empty filler (Dep.family (R.U b) (P.expand F))
    filler-typed = N.conversion
      (N.abstraction (N.universe b) (sample-sorted (N.extend N.empty (R.U b)) c))
      (Dep.family-sorted (N.universe b) (At.scheme-typed N.empty (At.P4 b c)))
      (CD.beta-rounds 2 refl)
    σ : Fin 2 → N.Term zero
    σ i = R.caseFin i filler (λ j → R.caseFin j (P.expand F) (λ ()))
    valid : Sub.TypedSub T.Γ N.empty σ
    valid i = A.fin-cases (λ i → N.Typ N.empty (σ i) (R.replace σ (N.lookup T.Γ i))) i
      filler-typed (λ j → A.fin-cases
        (λ j → N.Typ N.empty (σ (fsuc j)) (R.replace σ (N.lookup T.Γ (fsuc j)))) j
        (At.scheme-typed N.empty (At.P4 b c)) (λ ()))
  prefix-typed : P.Typed N.empty prefix
  prefix-typed = _ , Sub.typed-replace valid (snd T.second-typed)
  prefix-normal : N.Term zero
  prefix-normal = R.lam (R.U a)
    (R.lam (L.arrow (R.var fzero) (P.expand (P.atom (At.P5 b c))))
      (R.lam (R.pi (R.var (fsuc fzero)) (R.U b))
        (R.lam (R.var (fsuc (fsuc fzero)))
          (R.app (R.app (R.var (fsuc (fsuc fzero))) (R.var fzero))
            (R.app (R.var (fsuc fzero)) (R.var fzero))))))
  prefix-classifier : N.Term zero
  prefix-classifier = R.pi (R.U a)
    (R.pi (L.arrow (R.var fzero) (P.expand (P.atom (At.P5 b c))))
      (R.pi (R.pi (R.var (fsuc fzero)) (R.U b))
        (R.pi (R.var (fsuc (fsuc fzero))) (R.U c))))
  prefix-normal-typed : N.Typ N.empty prefix-normal prefix-classifier
  prefix-normal-typed = N.abstraction (N.universe a)
    (N.abstraction (L.arrow-sorted (N.lookup-var fzero) (At.scheme-typed _ (At.P5 b c)))
      (N.abstraction (N.product (N.lookup-var (fsuc fzero)) (N.universe b))
        (N.abstraction (N.lookup-var (fsuc (fsuc fzero)))
          (N.application {A = R.U b} {B = R.U c}
            (L.arrow-apply {B = At.subject (At.P5 b c)} (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var fzero))
            (N.application (N.lookup-var (fsuc fzero)) (N.lookup-var fzero))))))
  prefix-forward : R.Steps (P.expand prefix) prefix-normal
  prefix-forward = R.rounds-sound 32 (P.expand prefix)
  prefix-precise : N.Typ N.empty (P.expand prefix) prefix-classifier
  prefix-precise = P.retype-forward {t = prefix} N.wf-empty prefix-typed prefix-normal-typed prefix-forward

  module E where
    inner : P.Code zero
    inner = VF.Instance.code zero (suc a) (suc a) (P.universe a) (P.atom (At.I6 a b)) (P.atom (At.I6 a c))
    inner-typed : N.Typ N.empty (P.expand inner) (Meta.sort₂ a b (suc a))
    inner-typed = N.conversion
      (VF.Instance.typed zero (suc a) (suc a) (P.universe a) (P.atom (At.I6 a b)) (P.atom (At.I6 a c))
        (N.universe a) (At.scheme-typed N.empty (At.I6 a b)) (At.scheme-typed N.empty (At.I6 a c)))
      (Meta.sort₂-typed a b (suc a)) (CD.beta-rounds 4 refl)
    inner-normal : N.Term zero
    inner-normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
      (R.pi (R.var (fsuc fzero)) (R.U c)))
    inner-forward : R.Steps (P.expand inner) inner-normal
    inner-forward = R.steps-trans
      (VF.Instance.forward zero (suc a) (suc a) (P.universe a) (P.atom (At.I6 a b)) (P.atom (At.I6 a c)))
      (R.rounds-sound 4 (VF.Instance.normal zero (suc a) (suc a) (P.universe a) (P.atom (At.I6 a b)) (P.atom (At.I6 a c))))
    code : P.Code zero
    code = Meta.Fold.code a b (suc a) inner
    typed = Meta.Fold.typed a b (suc a) inner inner-typed
    normal : N.Term zero
    normal = R.lam (R.U a) (R.pi (R.pi (R.var fzero) (R.U b)) (R.pi (R.var (fsuc fzero)) (R.U c)))
    forward : R.Steps (P.expand code) normal
    forward = R.steps-trans (Meta.Fold.forward a b (suc a) inner inner-forward)
      (R.rounds-sound 4 (Meta.folded a b inner-normal))

  X Afam Dfam Efam maker : P.Code zero
  X = P.universe a
  Afam = P.constant zero zero X (P.universe h-rank) H
  Dfam = P.apply (Arrow.CodomainFirst.code a h-rank) H
  Efam = E.code
  maker = P.apply (P.atom (At.K1 h-rank a)) H
  hX : N.Typ N.empty (P.expand X) (R.U zero)
  hX = N.universe a
  hH : N.Typ N.empty (P.expand H) (R.U h-rank)
  hH = At.scheme-typed N.empty (At.P5 b c)
  hAfam : N.Typ N.empty (P.expand Afam) (L.arrow (P.expand X) (R.U h-rank))
  hAfam = P.constant-typed {D = X} {E = P.universe h-rank} {t = H}
    zero zero hX (N.universe h-rank) hH
  hDfam : N.Typ N.empty (P.expand Dfam) (L.arrow (P.expand X) (R.U d-rank))
  hDfam = N.application (Arrow.CodomainFirst.typed a h-rank N.empty N.wf-empty) hH
  hEfam : N.Typ N.empty (P.expand Efam) (L.arrow (P.expand X) (R.U e-rank))
  hEfam = E.typed
  Dfam-forward : R.Steps (P.expand Dfam)
    (R.lam (R.U a) (L.arrow (R.var fzero) (P.expand (P.atom (At.P5 b c)))))
  Dfam-forward = R.steps-trans
    (R.steps-app (Arrow.CodomainFirst.forward a h-rank) R.done) (R.next R.beta R.done)
  prefix-type-forward : R.Steps (VC.input (P.expand X) (P.expand Dfam) (P.expand Efam)) prefix-classifier
  prefix-type-forward = input-forward {X = P.expand X} {D = P.expand Dfam} {E = P.expand Efam}
    Dfam-forward (E.forward)
  hp : N.Typ N.empty (P.expand prefix) (VC.input (P.expand X) (P.expand Dfam) (P.expand Efam))
  hp = retype-input {u = zero} {d = d-rank} {e = e-rank} {Γ = N.empty}
    {X = P.expand X} {D = P.expand Dfam} {E = P.expand Efam}
    {f = P.expand prefix} {T = prefix-classifier} hX hDfam hEfam prefix-precise prefix-type-forward
  maker-normal : N.Term zero
  maker-normal = R.lam (R.U a) (R.lam (P.expand (P.atom (At.P5 b c)))
    (R.lam (R.var (fsuc fzero)) (R.var (fsuc fzero))))
  maker-forward : R.Steps (P.expand maker) maker-normal
  maker-forward = R.next R.beta R.done
  maker-typed : N.Typ N.empty (P.expand maker) (VC.input (P.expand X) (P.expand Afam) (P.expand Dfam))
  maker-typed = N.conversion
    (N.application (At.scheme-typed N.empty (At.K1 h-rank a)) hH)
    (VC.input-sorted hX hAfam hDfam)
    (N.beta-sym (Conf.steps-beta (R.steps-pi R.done
      (R.steps-pi (P.opened-forward (P.constant-forward zero zero X (P.universe h-rank) H))
        (Read.rename-steps fsuc (P.opened-forward Dfam-forward))))))
  code : P.Code zero
  code = Apply.Instance.code zero h-rank d-rank e-rank X Afam Dfam Efam prefix maker
  initially-typed = Apply.Instance.typed zero h-rank d-rank e-rank X Afam Dfam Efam prefix maker
    hX hAfam hDfam hEfam hp maker-typed
  normal : N.Term zero
  normal = R.lam (R.U a) (R.lam (P.expand (P.atom (At.P5 b c)))
    (R.lam (R.pi (R.var (fsuc fzero)) (R.U b))
      (R.lam (R.var (fsuc (fsuc fzero)))
        (R.app (R.var (fsuc (fsuc fzero)))
          (R.app (R.var (fsuc fzero)) (R.var fzero))))))
  classifier : N.Term zero
  classifier = R.pi (R.U a) (R.pi (P.expand (P.atom (At.P5 b c)))
    (R.pi (R.pi (R.var (fsuc fzero)) (R.U b))
      (R.pi (R.var (fsuc (fsuc fzero))) (R.U c))))
  normal-typed : N.Typ N.empty normal classifier
  normal-typed = N.abstraction (N.universe a)
    (N.abstraction (At.scheme-typed _ (At.P5 b c))
      (N.abstraction (N.product (N.lookup-var (fsuc fzero)) (N.universe b))
        (N.abstraction (N.lookup-var (fsuc (fsuc fzero)))
          (N.application (N.lookup-var (fsuc (fsuc fzero)))
            (N.application (N.lookup-var (fsuc fzero)) (N.lookup-var fzero))))))
  forward : R.Steps (P.expand code) normal
  forward = R.steps-trans
    (Apply.Instance.forward zero h-rank d-rank e-rank X Afam Dfam Efam prefix maker)
    (R.steps-trans (R.steps-lam R.done
      (R.steps-lam (P.opened-forward (P.constant-forward zero zero X (P.universe h-rank) H))
        (R.steps-app
          (R.steps-app (Read.rename-steps fsuc (Read.rename-steps fsuc prefix-forward)) R.done)
          (R.steps-app (R.steps-app (Read.rename-steps fsuc (Read.rename-steps fsuc maker-forward)) R.done) R.done))))
      (R.rounds-sound 4 _))
  typed : N.Typ N.empty (P.expand code) classifier
  typed = P.retype-forward {t = code} N.wf-empty (_ , initially-typed) normal-typed forward


  family-rank = max (suc h-rank) e-rank
  family-head : P.Code zero
  family-head = P.apply (Arrow.Arrow.code h-rank e-rank) H
  family : P.Code zero
  family = Comp.Instance.Applied.program zero zero zero X (P.universe e-rank)
    (P.universe family-rank) family-head Efam
  family-typed : N.Typ N.empty (P.expand family) (L.arrow (P.expand X) (R.U family-rank))
  family-typed = Comp.Instance.Applied.program-typed zero zero zero X (P.universe e-rank)
    (P.universe family-rank) family-head Efam hX (N.universe e-rank) (N.universe family-rank)
    (N.application (Arrow.Arrow.typed h-rank e-rank N.empty N.wf-empty) hH) hEfam
  family-normal : N.Term zero
  family-normal = R.lam (R.U a) (R.pi (At.subject (At.P5 b c))
    (R.pi (R.pi (R.var (fsuc fzero)) (R.U b))
      (R.pi (R.var (fsuc (fsuc fzero))) (R.U c))))
  family-forward : R.Steps (P.expand family) family-normal
  family-forward = R.steps-trans
    (Comp.Instance.Applied.program-forward zero zero zero X (P.universe e-rank)
      (P.universe family-rank) family-head Efam)
    (arrow-family-forward a h-rank e-rank (P.expand H) (P.expand Efam) (E.forward))
  typed-family : N.Typ N.empty (P.expand code) (Dep.family (P.expand X) (P.expand family))
  typed-family = retype-family-forward {a = zero} {b = family-rank} {Γ = N.empty}
    {X = P.expand X} {E = P.expand family} {f = P.expand code}
    hX family-typed typed family-forward
