{-# OPTIONS --cubical --safe --guardedness #-}
module NativeFiniteChoiceNaturality where

-- Literal replacement laws for the finite-choice compiler. These retain
-- annotations, and will be used to close arbitrary finite operation tables.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import NativeTyping as N
import NativeAlgebra as Algebra
import NativeChurchChoice as C
import NativeCatalogueTelescope as T
import NativeTelescopeFold as F
import BoundedReduction as R
private variable n m k r : Nat

branches-replace : (σ : Fin m → N.Term n) (r k : Nat) (X : N.Term m)
  → T.replace-telescope σ (C.branches r k X) ≡ C.branches r k (R.replace σ X)
branches-replace σ r zero X = refl
branches-replace σ r (suc k) X = cong (T.bind (R.replace σ X))
  (branches-replace (R.liftSubstitution σ) r k (R.shift X)
    ∙ cong (C.branches r k) (Algebra.replace-shift σ X))
telescope-replace : (σ : Fin m → N.Term n) (r k : Nat)
  → T.replace-telescope σ (C.telescope r k) ≡ C.telescope r k
telescope-replace σ r k = cong (T.bind (R.U r))
  (branches-replace (R.liftSubstitution σ) r k (R.var fzero))

raise-replace : {rs : St.Ranks k} (ts : T.Telescope m rs r)
  (σ : Fin m → N.Term n) (t : N.Term m)
  → R.replace (F.lift-all k σ) (C.raise ts t)
    ≡ C.raise (T.replace-telescope σ ts) (R.replace σ t)
raise-replace (T.end X) σ t = refl
raise-replace (T.bind A ts) σ t = raise-replace ts (R.liftSubstitution σ) (R.shift t)
  ∙ cong (C.raise (T.replace-telescope (R.liftSubstitution σ) ts)) (Algebra.replace-shift σ t)

argument-replace : (σ : Fin m → N.Term n) (k : Nat) (i : Fin k)
  → R.replace (F.lift-all k σ) (C.argument k i) ≡ C.argument k i
argument-replace σ zero ()
argument-replace σ (suc k) i = St.fin-cases
  (λ i → R.replace (F.lift-all (suc k) σ) (C.argument (suc k) i) ≡ C.argument (suc k) i) i
  (raise-replace (C.branches zero k (R.var fzero)) (R.liftSubstitution σ) (R.var fzero)
    ∙ cong (λ ts → C.raise ts (R.var fzero))
      (branches-replace (R.liftSubstitution σ) zero k (R.var fzero)))
  (argument-replace (R.liftSubstitution σ) k)

raised-replace : (σ : Fin m → N.Term n) (r k : Nat) (c : N.Term m)
  → R.replace (F.lift-all (suc k) σ) (C.raise (C.telescope r k) c)
    ≡ C.raise (C.telescope r k) (R.replace σ c)
raised-replace σ r k c = raise-replace (C.telescope r k) σ c
  ∙ cong (λ ts → C.raise ts (R.replace σ c)) (telescope-replace σ r k)
carrier-replace : (σ : Fin m → N.Term n) (r k : Nat)
  → R.replace (F.lift-all (suc k) σ) (F.last-type (C.branches r k (R.var fzero)))
    ≡ F.last-type (C.branches r k (R.var fzero))
carrier-replace σ r k = cong (R.replace (F.lift-all (suc k) σ)) (C.last-exact r k (R.var fzero))
  ∙ raise-replace (C.branches r k (R.var fzero)) (R.liftSubstitution σ) (R.var fzero)
  ∙ cong (λ ts → C.raise ts (R.var fzero)) (branches-replace (R.liftSubstitution σ) r k (R.var fzero))
  ∙ sym (C.last-exact r k (R.var fzero))

map-body-replace : (σ : Fin m → N.Term n) (r k l : Nat) (f : Fin k → Fin l) (c : N.Term m)
  → R.replace (F.lift-all (suc l) σ) (C.map-body r k l f c)
    ≡ C.map-body r k l f (R.replace σ c)
map-body-replace σ r k l f c = C.apply-replace (F.lift-all (suc l) σ) k
  (R.app (C.raise (C.telescope r l) c) (F.last-type (C.branches r l (R.var fzero))))
  (λ i → C.argument l (f i))
  ∙ C.apply-cong k _ _ _ _ (cong₂ R.app (raised-replace σ r l c) (carrier-replace σ r l))
    (λ i → argument-replace (R.liftSubstitution σ) l (f i))
map-replace : (σ : Fin m → N.Term n) (r k l : Nat) (f : Fin k → Fin l) (c : N.Term m)
  → R.replace σ (C.map r k l f c) ≡ C.map r k l f (R.replace σ c)
map-replace σ r k l f c = sym (F.close-replace (C.telescope r l) (C.map-body r k l f c) σ)
  ∙ cong₂ (λ ts body → F.close ts body) (telescope-replace σ r l) (map-body-replace σ r k l f c)
