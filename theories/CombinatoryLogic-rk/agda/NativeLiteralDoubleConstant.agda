{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralDoubleConstant where

-- A supplied value constant under both polymorphic catalogue binders.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
open import FiniteSyntax using (Fin; fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralProgramSubstitution as Action
import NativeLiteralConstantDomain as CD
import NativeLiteralDependentComposition as Dep
import NativeLiteralVaryingValue as Value
import NativeLiteralDoubleMap as Map
import NativeTyping as N
import NativeSubstitution as Sub
import NativeAlgebra as A
import NativeLeibniz as L
import BoundedReduction as R

module Recipe {n : Nat} (a b e : Nat) (Z t : P.Code n) where
  X Y : P.Code n
  X = P.universe a
  Y = P.atom (At.I6 a b)
  T = P.constant zero zero X (P.universe e) Z
  v = P.constant zero e X Z t
  module Result = Value.Instance zero (suc a) e X Y T v
  code = Result.code

module Template (a b e : Nat) where
  Γ = N.extend (N.extend N.empty (R.U e)) (R.var fzero)
  wf : N.WellFormed Γ
  wf = N.wf-extend (N.wf-extend N.wf-empty (N.universe e)) (N.lookup-var fzero)
  Z t : P.Code 2
  Z = P.free (fsuc fzero)
  t = P.free fzero
  hZ : N.Typ Γ (P.expand Z) (R.U e)
  hZ = N.lookup-var (fsuc fzero)
  ht : N.Typ Γ (P.expand t) (P.expand Z)
  ht = N.lookup-var fzero
  module Q = Recipe a b e Z t
  hX = N.universe {Γ = Γ} a
  hY = At.scheme-typed Γ (At.I6 a b)
  hT = P.constant-typed {D = Q.X} {E = P.universe e} {t = Z} zero zero hX (N.universe e) hZ
  hv = P.constant-typed {D = Q.X} {E = Z} {t = t} zero e hX hZ ht
  typed = Q.Result.typed hX hY hT
    (N.conversion hv (Dep.family-sorted hX hT) (CD.beta-rounds 4 refl))
  normal : N.Term 2
  normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
    (R.var (fsuc (fsuc fzero))))
  classifier = Map.input a b (P.expand Z)
  normal-typed : N.Typ Γ normal classifier
  normal-typed = N.abstraction hX (N.abstraction
    (L.arrow-sorted (N.lookup-var fzero) (N.universe b))
    (Sub.weakening (Sub.weakening ht)))
  forward : R.Steps (P.expand Q.code) normal
  forward = R.steps-trans Q.Result.forward (R.rounds-sound 4 Q.Result.normal)
  precisely-typed : N.Typ Γ (P.expand Q.code) classifier
  precisely-typed = P.retype-forward {t = Q.code} wf (_ , typed) normal-typed forward

module Instance (a b e : Nat) (Z t : P.Code zero) where
  module T = Template a b e
  module Q = Recipe a b e Z t
  code = Q.code
  images : Fin 2 → P.Code zero
  images i = R.caseFin i t (λ j → R.caseFin j Z (λ ()))
  σ : Fin 2 → N.Term zero
  σ i = P.expand (images i)
  typed : N.Typ N.empty (P.expand Z) (R.U e)
    → N.Typ N.empty (P.expand t) (P.expand Z)
    → N.Typ N.empty (P.expand code) (Map.input a b (P.expand Z))
  typed hZ ht = Action.typed images valid {t = T.Q.code} T.precisely-typed
    where
    valid : Sub.TypedSub T.Γ N.empty σ
    valid i = A.fin-cases (λ i → N.Typ N.empty (σ i) (R.replace σ (N.lookup T.Γ i))) i ht
      (λ j → A.fin-cases (λ j → N.Typ N.empty (σ (fsuc j)) (R.replace σ (N.lookup T.Γ (fsuc j)))) j hZ (λ ()))
  normal : N.Term zero
  normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b)) (R.shift (R.shift (P.expand t))))
  forward : R.Steps (P.expand code) normal
  forward = subst2 R.Steps (Action.expand-replace images T.Q.code) refl (Action.steps σ T.forward)
