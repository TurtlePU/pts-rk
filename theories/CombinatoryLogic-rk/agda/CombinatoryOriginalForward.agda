{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryOriginalForward where

-- Every original structural graph has a represented combinatory program
-- reducing FORWARD to its exact original annotated syntax. Recursion is on
-- the graph's actual children, including its literal domain annotation.
open import PTSPrelude
import Cubical.HITs.PropositionalTruncation as PT
open PT using (∣_∣₁; squash₁)
import StrongCombinatory as C
import AnnotatedCombinatorySource as Annotated
import CombinatoryOriginalGraph as G
import CombinatoryQuotientTypeCodes as Codes
import CombinatoryQuotientAbstraction as Lambda
import CombinatoryForwardFrames as F
import CombinatoryForwardApplication as Application
import CombinatoryForwardBinders as Binders
import BoundedReduction as Raw
private module S = Annotated.CatalogueSource
open F using (Forward; Witness; witness; retarget)

forward : ∀ {n Γ ν raw t} → G.Graph {n} {Γ} ν raw t
  → (Ω : S.Context n) (p : F.actual Ω ≡ (Γ , ν))
  → Forward Ω (F.pull p t) raw
forward (G.universe i) Ω p = retarget (sym (F.pull-universe p i))
  ∣ witness (S.universe i) (S.universe-code i) Raw.done ∣₁
forward (G.variable-term i) Ω p = retarget (sym (F.pull-variable p i))
  ∣ witness (S.var i) (S.variable-code i) Raw.done ∣₁
forward (G.application {u = u} {v = v} d f x) Ω p =
  Application.at-frame Ω p u v d (forward f Ω p) (forward x Ω p)
forward (G.abstraction {A = A} {b = body} D t d e) Ω p = PT.rec squash₁ make
  (retarget (F.pull-code p D) (forward d Ω p))
  where
  make : Witness Ω (Codes.code (F.pull-type p D)) A
    → Forward Ω (F.pull p (Lambda.abstraction D t)) (Raw.lam A body)
  make (witness code rd hd) = Binder.abstraction t hd
    (forward e Binder.extended Binder.ext-path)
    where module Binder = Binders.Binder Ω p D code rd
forward (G.product {A = A} {B = B} D E d e) Ω p = PT.rec squash₁ make
  (retarget (F.pull-code p D) (forward d Ω p))
  where
  make : Witness Ω (Codes.code (F.pull-type p D)) A
    → Forward Ω (F.pull p (Codes.code (C.Pi D E))) (Raw.pi A B)
  make (witness code rd hd) = Binder.product E hd
    (forward e Binder.extended Binder.ext-path)
    where module Binder = Binders.Binder Ω p D code rd
