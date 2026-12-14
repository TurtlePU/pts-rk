{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryForwardAnnotationTyping where

-- The application step for interpreting source representations. Each raw
-- child is ALREADY originally typed; only its classifier is converted. No
-- typing judgment is recovered backwards from beta reduction of a subject.
open import PTSPrelude
open import FiniteSyntax using (fzero)
import CombinatoryAnnotatedCode as A
import CombinatoryNativeAnnotations as Ann
import NativeTyping as N
import NativeSubstitution as Sub
import NativeAlgebra as Algebra
import BoundedReduction as R
private module T = A.Syntax A.CatalogueAtom

module Application {n a b : Nat} {Γ : N.Context n}
  {D E f x : T.Code n} {TD TE TF TX : N.Term n}
  (d : N.Typ Γ (Ann.expand D) TD) (e : N.Typ Γ (Ann.expand E) TE)
  (function : N.Typ Γ (Ann.expand f) TF) (argument : N.Typ Γ (Ann.expand x) TX)
  (pd : N.Beta TD (R.U a))
  (pe : N.Beta TE (R.pi (Ann.expand D) (R.U b)))
  (pf : N.Beta TF (R.pi (Ann.expand D) (Ann.opened E)))
  (px : N.Beta TX (Ann.expand D)) where

  domain : N.Typ Γ (Ann.expand D) (R.U a)
  domain = N.conversion d (N.universe a) pd

  family : N.Typ Γ (Ann.expand E) (R.pi (Ann.expand D) (R.U b))
  family = N.conversion e (N.product domain (N.universe b)) pe

  opened : N.Typ (N.extend Γ (Ann.expand D)) (Ann.opened E) (R.U b)
  opened = N.application (Sub.weakening family) (N.lookup-var fzero)

  function-typed : N.Typ Γ (Ann.expand f) (R.pi (Ann.expand D) (Ann.opened E))
  function-typed = N.conversion function (N.product domain opened) pf

  argument-typed : N.Typ Γ (Ann.expand x) (Ann.expand D)
  argument-typed = N.conversion argument domain px

  coherent : Ann.Coherent Γ D → Ann.Coherent Γ E → Ann.Coherent Γ f → Ann.Coherent Γ x
    → Ann.Coherent Γ (T.application a b D E f x)
  coherent cD cE cf cx = Ann.application cD cE cf cx domain family function-typed argument-typed

  result-classifier : N.Typ Γ (R.app (Ann.expand E) (Ann.expand x)) (R.U b)
  result-classifier = N.application family argument-typed

  result : N.Typ Γ (Ann.expand (T.application a b D E f x)) (R.app (Ann.expand E) (Ann.expand x))
  result = subst (N.Typ Γ (R.app (Ann.expand f) (Ann.expand x)))
    (cong (λ t → R.app t (Ann.expand x)) (Algebra.substitute-shift (Ann.expand E) (Ann.expand x)))
    (N.application function-typed argument-typed)
