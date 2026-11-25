{-# OPTIONS --cubical --safe --guardedness #-}
module DependentStrongImages where

-- Strong readback of binder-free image programs. Native syntax is used only
-- for interpretation and its proofs. This invariant does not identify all
-- beta-equal source codes: deterministic metadata reconstruction is separate.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Nat.Order using (_<_)
import BoundedReduction as Raw
import NativeTyping as Native
import NativeCombinators as Atom
import NativeAlgebra as Algebra
import NativeInversion as Inversion
import NativeConfluence as Confluence
import NativePreservation as Preservation
import NativeRanks as Ranks
import NativeSafety as Safety
import DependentCombinatoryMachine as Machine
import DependentCombinatoryReadback as Readback
open import DependentBracketImages

private
  variable n : Nat

mutual
  data Strong {n : Nat} : Code n → Set where
    universe : (i : Nat) → Strong {n} (atom (Machine.universe i))
    neutral : {t : Code n} → Neutral t → Strong t
    function : {A f : Code n} {b : Code (suc n)}
      → Image A f b → Strong A → Strong b → Strong f
    product : (a r : Nat) {A F : Code n} {b : Code (suc n)}
      → Image A F b → Strong A → Strong b
      → Strong (atom (Machine.p a r) · A · F)

  data Neutral {n : Nat} : Code n → Set where
    free : (i : Raw.Fin n) → Neutral (var i)
    application : {f x : Code n} → Neutral f → Strong x → Neutral (f · x)

mutual
  readback : {t : Code n} → Strong t → Native.Term n
  readback (universe i) = Raw.U i
  readback (neutral p) = read-neutral p
  readback (function p A b) = Raw.lam (readback A) (readback b)
  readback (product a r p A b) = Raw.pi (readback A) (readback b)

  read-neutral : {t : Code n} → Neutral t → Native.Term n
  read-neutral (free i) = Raw.var i
  read-neutral (application f x) = Raw.app (read-neutral f) (readback x)

neutral-head : {t : Code n} (p : Neutral t) → Raw.NotLambda (read-neutral p)
neutral-head (free i) = tt
neutral-head (application f x) = tt

mutual
  readback-normal : {t : Code n} (p : Strong t) → Raw.Normal (readback p)
  readback-normal (universe i) = tt
  readback-normal (neutral p) = read-neutral-normal p
  readback-normal (function p A b) = readback-normal A , readback-normal b
  readback-normal (product a r p A b) = readback-normal A , readback-normal b

  read-neutral-normal : {t : Code n} (p : Neutral t) → Raw.Normal (read-neutral p)
  read-neutral-normal (free i) = tt
  read-neutral-normal (application f x) =
    read-neutral-normal f , readback-normal x , neutral-head f

private
  open-sound : {A f : Code n} {b : Code (suc n)} → Image A f b
    → Raw.Steps (Raw.app (Raw.shift (expand f)) (Raw.var fzero)) (expand b)
  open-sound {b = b} p = Raw.steps-trans
    (Raw.steps-app (Readback.rename-steps fsuc (image-sound p)) Raw.done)
    (subst (Raw.Steps _) (Readback.opening-identity (expand b)) (Raw.next Raw.beta Raw.done))

mutual
  readback-sound : {t : Code n} (p : Strong t) → Raw.Steps (expand t) (readback p)
  readback-sound (universe i) = Raw.done
  readback-sound (neutral p) = read-neutral-sound p
  readback-sound (function p A b) = Raw.steps-trans (image-sound p)
    (Raw.steps-lam (readback-sound A) (readback-sound b))
  readback-sound (product a r {A} {F} p na nb) = Raw.steps-trans
    (Atom.P-beta a r (expand A) (expand F))
    (Raw.steps-pi (readback-sound na) (Raw.steps-trans (open-sound p) (readback-sound nb)))

  read-neutral-sound : {t : Code n} (p : Neutral t) → Raw.Steps (expand t) (read-neutral p)
  read-neutral-sound (free i) = Raw.done
  read-neutral-sound (application f x) = Raw.steps-app (read-neutral-sound f) (readback-sound x)

readback-typed : {Γ : Native.Context n} {t : Code n} {T : Native.Term n}
  → Native.WellFormed Γ → Native.Typ Γ (expand t) T → (p : Strong t)
  → Native.Typ Γ (readback p) T
readback-typed wf ht p = Preservation.subject-reductions wf ht (readback-sound p)

readback-independent : {t : Code n} (p q : Strong t) → readback p ≡ readback q
readback-independent p q = Confluence.normal-results-coherent Native.beta-refl
  (readback-sound p) (readback-sound q) (readback-normal p) (readback-normal q)

private
  replace-steps : ∀ {m n} (σ : Fin m → Native.Term n) {t u}
    → Raw.Steps t u → Raw.Steps (Raw.replace σ t) (Raw.replace σ u)
  replace-steps σ Raw.done = Raw.done
  replace-steps σ (Raw.next p ps) = Raw.next (Algebra.step-replace σ p) (replace-steps σ ps)

  lift-values : ∀ {m n} {σ τ : Fin m → Native.Term n}
    → (∀ i → Raw.Steps (σ i) (τ i)) → (i : Fin (suc m))
    → Raw.Steps (Raw.liftSubstitution σ i) (Raw.liftSubstitution τ i)
  lift-values {σ = σ} {τ} ps i = Raw.caseFin-rel Raw.Steps i
    (Raw.var fzero) (λ j → Raw.shift (σ j))
    (Raw.var fzero) (λ j → Raw.shift (τ j)) Raw.done
    (λ j → Readback.rename-steps fsuc (ps j))

  replace-values : ∀ {m n} (t : Native.Term m) {σ τ : Fin m → Native.Term n}
    → (∀ i → Raw.Steps (σ i) (τ i))
    → Raw.Steps (Raw.replace σ t) (Raw.replace τ t)
  replace-values (Raw.U i) ps = Raw.done
  replace-values (Raw.var i) ps = ps i
  replace-values (Raw.pi A B) ps = Raw.steps-pi
    (replace-values A ps) (replace-values B (lift-values ps))
  replace-values (Raw.lam A b) ps = Raw.steps-lam
    (replace-values A ps) (replace-values b (lift-values ps))
  replace-values (Raw.app f x) ps = Raw.steps-app (replace-values f ps) (replace-values x ps)

-- Administrative bracket reductions are separated from the generated
-- hereditary redexes by an actual forward simulation, including annotations.
apply-readback-sound : {A f x : Code n} {b : Code (suc n)} (p : Image A f b)
  (nb : Strong b) (nx : Strong x)
  → Raw.Steps (expand (apply-image p x)) (Raw.substitute (readback nb) (readback nx))
apply-readback-sound {x = x} {b = b} p nb nx = subst
  (λ t → Raw.Steps t (Raw.substitute (readback nb) (readback nx)))
  (sym (cong (λ z → expand (replace (single x) z)) (open-exact p)
    ∙ expand-substitute b x))
  (Raw.steps-trans (replace-steps (Raw.single (expand x)) (readback-sound nb))
    (replace-values (readback nb)
      (λ i → Raw.caseFin-rel Raw.Steps i (expand x) Raw.var
        (readback nx) Raw.var (readback-sound nx) (λ j → Raw.done))))

-- The structural decrease used when descending beneath a known function.
-- Substitution itself may increase tree size and receives no false size bound.
body-smaller : {A f : Code n} {b : Code (suc n)} (p : Image A f b)
  → nodes (open-image p) < nodes f
body-smaller = open-smaller

-- For an application of semantic normal forms, every new redex has rank
-- at most the argument's type rank, which is strictly below the function's
-- rank. Equal-rank codomains do not enter this decrease.
hereditary-rank-drop : {Γ : Native.Context n} {A f x : Code n}
  {b : Code (suc n)} {D : Native.Term n} {E : Native.Term (suc n)} {r : Nat}
  → Native.WellFormed Γ → (p : Image A f b)
  → (nA : Strong A) → (nb : Strong b) → (nx : Strong x)
  → Native.Typ Γ (readback (function p nA nb)) (Raw.pi D E)
  → Native.Typ Γ (readback nx) D
  → Ranks.TypeRank Γ (readback (function p nA nb)) r
  → Σ Nat (λ q → (q < r) × Native.RedexBound Γ
      (Raw.substitute (readback nb) (readback nx)) q)
hereditary-rank-drop wf p nA nb nx hf hx hr
  with Ranks.application-argument-rank wf hf hx hr | Inversion.lam-inversion hf
... | q , hxq , q<r | a , B , hA , hb , e with Confluence.pi-injective e
... | eA , eB = q , q<r , Safety.safe-to-bound
  (Safety.safe-substitution {d = zero} wf (Native.wf-extend wf hA)
    (Native.conversion hx hA (Native.beta-sym eA)) hb hxq
    (Safety.normal-rank-safe _ zero (readback-normal nx))
    (Safety.normal-rank-safe _ zero (readback-normal nb)))
