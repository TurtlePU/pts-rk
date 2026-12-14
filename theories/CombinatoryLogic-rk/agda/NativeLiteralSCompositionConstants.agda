{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSCompositionConstants where

open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralDoubleVaryingValue as V
import NativeLiteralDoubleValueReadback as Readback
import NativeLiteralDoubleVaryingClassifier as Classifier
import NativeLiteralDoubleClassifierAlgebra as ClassifierAlgebra
import NativeLiteralDoubleVaryingAlgebra as A
import NativeLiteralDoubleConstant as Constant
import NativeLiteralDoubleValues as Values
import NativeLiteralSCompositionInputs as Inputs
import NativeLiteralSCompositionStart as Start
import NativeLiteralSProductFirstTable as First
import NativeLiteralSProductMetadata as Meta
import NativeLiteralConstantDomain as CD
import NativeTyping as N
import NativePreservation as Pres
import BoundedReduction as R

module Build (a b c : Nat) where
  k = max (suc a) (suc b)
  d = suc a
  r = max (suc b) c
  s = max (suc a) r
  G : P.Code zero
  G = Start.Build.G a b c First.s1
  hG : N.Typ N.empty (P.expand G) (Meta.sort₂ a b k)
  hG = Start.Build.hG a b c First.s1
  G-normal = Start.Build.source a b c First.s1
  G-forward = Start.Build.source-forward a b c First.s1
  A₂ : N.Term 2
  A₂ = R.var (fsuc fzero)
  Cdom : N.Term 2
  Cdom = R.pi A₂ (R.pi (R.app (R.var (fsuc fzero)) (R.var fzero)) (R.U c))
  Γ = N.extend (Values.Γ a b) Cdom
  C-sorted : N.Typ (Values.Γ a b) Cdom (R.U k)
  C-sorted = N.product (N.lookup-var (fsuc fzero))
    (N.product (N.application (N.lookup-var (fsuc fzero)) (N.lookup-var fzero)) (N.universe c))
  wrap : ∀ {v T} → N.Typ Γ v T → N.Typ N.empty
    (R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b)) (R.lam Cdom v)))
    (R.pi (R.U a) (R.pi (R.pi (R.var fzero) (R.U b)) (R.pi Cdom T)))
  wrap h = N.abstraction (N.universe a)
    (N.abstraction (N.product (N.lookup-var fzero) (N.universe b)) (N.abstraction C-sorted h))
  module B where
    Z : P.Code zero
    Z = Constant.Instance.code a b zero (P.universe zero) (P.universe d)
    hZ : N.Typ N.empty (P.expand Z) (Meta.sort₂ a b zero)
    hZ = Constant.Instance.typed a b zero (P.universe zero) (P.universe d) (N.universe zero) (N.universe d)
    Z-normal = Constant.Instance.normal a b zero (P.universe zero) (P.universe d)
    Z-forward = Constant.Instance.forward a b zero (P.universe zero) (P.universe d)
    v : P.Code zero
    v = Inputs.Build.Domain.code a b c
    v-normal = Inputs.Build.Domain.normal a b c
    v-forward = Inputs.Build.Domain.forward a b c
    hv : N.Typ N.empty (P.expand v) (Values.values a b (P.expand Z))
    hv = Values.retarget {a = a} {b = b} {z = zero} {Z = P.expand Z} {Z′ = Z-normal} {v = P.expand v} hZ Z-forward (N.conversion (Inputs.Build.Domain.typed a b c)
      (Values.values-sorted (Pres.subject-reductions N.wf-empty hZ Z-forward)) (CD.beta-rounds 4 refl))
    module Type where
      rank = max (suc k) zero
      code : P.Code zero
      code = Classifier.Build.code a b zero k Z G v hZ hG hv
      classifier = Meta.sort₂ a b rank
      typed : N.Typ N.empty (P.expand code) classifier
      typed = Classifier.Build.typed a b zero k Z G v hZ hG hv
      normal : N.Term zero
      normal = R.rounds 4 (ClassifierAlgebra.normal a b Z-normal G-normal)
      readback : R.Steps (ClassifierAlgebra.normal a b (P.expand Z) (P.expand G)) normal
      readback = R.steps-trans
        (Classifier.normal-steps a b {Z = P.expand Z} {Z′ = Z-normal} {D = P.expand G} {D′ = G-normal} Z-forward G-forward)
        (R.rounds-sound 4 (ClassifierAlgebra.normal a b Z-normal G-normal))
      forward : R.Steps (P.expand code) normal
      forward = R.steps-trans
        (Classifier.Build.forward a b zero k Z G v hZ hG hv) readback
    code : P.Code zero
    code = Readback.Build.code a b zero k Z G v hZ hG hv
    normal : N.Term zero
    normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
      (R.lam Cdom (R.pi (R.var (fsuc (fsuc fzero))) (R.U r))))
    classifier : N.Term zero
    classifier = R.pi (R.U a) (R.pi (R.pi (R.var fzero) (R.U b)) (R.pi Cdom (R.U d)))
    normal-typed : N.Typ N.empty normal classifier
    normal-typed = wrap (N.product (N.lookup-var (fsuc (fsuc fzero))) (N.universe r))
    readback : R.Steps (A.Shape.normal a b zero k (P.expand G) (P.expand v)) normal
    readback = R.steps-trans (V.normal-steps a b zero k {D = P.expand G} {D′ = G-normal} {v = P.expand v} {v′ = v-normal} G-forward v-forward)
      (R.rounds-sound 4 (A.Shape.normal a b zero k G-normal v-normal))
    forward : R.Steps (P.expand code) normal
    forward = Readback.Build.forward a b zero k Z G v hZ hG hv {target = normal} readback
    typed : N.Typ N.empty (P.expand code) classifier
    typed = Readback.Build.typed a b zero k Z G v hZ hG hv {target = normal} {T = classifier} normal-typed readback

  module C where
    Z : P.Code zero
    Z = Inputs.Build.CodomainType.code a b c
    hZ : N.Typ N.empty (P.expand Z) (Meta.sort₂ a b (suc d))
    hZ = Inputs.Build.CodomainType.typed a b c
    Z-normal = Inputs.Build.CodomainType.normal a b c
    Z-forward = Inputs.Build.CodomainType.forward a b c
    v : P.Code zero
    v = Inputs.Build.CodomainFamily.code a b c
    v-normal = Inputs.Build.CodomainFamily.normal a b c
    v-forward = Inputs.Build.CodomainFamily.forward a b c
    hv : N.Typ N.empty (P.expand v) (Values.values a b (P.expand Z))
    hv = Values.retarget {a = a} {b = b} {z = (suc d)} {Z = P.expand Z} {Z′ = Z-normal} {v = P.expand v} hZ Z-forward (N.conversion (Inputs.Build.CodomainFamily.typed a b c)
      (Values.values-sorted (Pres.subject-reductions N.wf-empty hZ Z-forward)) (CD.beta-rounds 4 refl))
    module Type where
      rank = max (suc k) (suc d)
      code : P.Code zero
      code = Classifier.Build.code a b (suc d) k Z G v hZ hG hv
      classifier = Meta.sort₂ a b rank
      typed : N.Typ N.empty (P.expand code) classifier
      typed = Classifier.Build.typed a b (suc d) k Z G v hZ hG hv
      normal : N.Term zero
      normal = R.rounds 4 (ClassifierAlgebra.normal a b Z-normal G-normal)
      readback : R.Steps (ClassifierAlgebra.normal a b (P.expand Z) (P.expand G)) normal
      readback = R.steps-trans
        (Classifier.normal-steps a b {Z = P.expand Z} {Z′ = Z-normal} {D = P.expand G} {D′ = G-normal} Z-forward G-forward)
        (R.rounds-sound 4 (ClassifierAlgebra.normal a b Z-normal G-normal))
      forward : R.Steps (P.expand code) normal
      forward = R.steps-trans
        (Classifier.Build.forward a b (suc d) k Z G v hZ hG hv) readback
    code : P.Code zero
    code = Readback.Build.code a b (suc d) k Z G v hZ hG hv
    normal : N.Term zero
    normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
      (R.lam Cdom (R.lam (R.pi (R.var (fsuc (fsuc fzero))) (R.U r)) (R.U s))))
    classifier : N.Term zero
    classifier = R.pi (R.U a) (R.pi (R.pi (R.var fzero) (R.U b))
      (R.pi Cdom (R.pi (R.pi (R.var (fsuc (fsuc fzero))) (R.U r)) (R.U zero))))
    normal-typed : N.Typ N.empty normal classifier
    normal-typed = wrap (N.abstraction (N.product (N.lookup-var (fsuc (fsuc fzero))) (N.universe r)) (N.universe s))
    readback : R.Steps (A.Shape.normal a b (suc d) k (P.expand G) (P.expand v)) normal
    readback = R.steps-trans (V.normal-steps a b (suc d) k {D = P.expand G} {D′ = G-normal} {v = P.expand v} {v′ = v-normal} G-forward v-forward)
      (R.rounds-sound 4 (A.Shape.normal a b (suc d) k G-normal v-normal))
    forward : R.Steps (P.expand code) normal
    forward = Readback.Build.forward a b (suc d) k Z G v hZ hG hv {target = normal} readback
    typed : N.Typ N.empty (P.expand code) classifier
    typed = Readback.Build.typed a b (suc d) k Z G v hZ hG hv {target = normal} {T = classifier} normal-typed readback

  module F where
    Z : P.Code zero
    Z = Inputs.Build.FunctionType.code a b c
    hZ : N.Typ N.empty (P.expand Z) (Meta.sort₂ a b (suc d))
    hZ = Inputs.Build.FunctionType.typed a b c
    Z-normal = Inputs.Build.FunctionType.normal a b c
    Z-forward = Inputs.Build.FunctionType.forward a b c
    v : P.Code zero
    v = Inputs.Build.Function.code a b c
    v-normal = Inputs.Build.Function.normal a b c
    v-forward = Inputs.Build.Function.forward a b c
    v-normal-typed : N.Typ N.empty v-normal (Values.values a b Z-normal)
    v-normal-typed = N.conversion
      (N.abstraction (N.universe a) (N.abstraction (N.product (N.lookup-var fzero) (N.universe b))
        (N.application (At.scheme-typed _ (At.P1 a r)) (N.lookup-var (fsuc fzero)))))
      (Values.values-sorted (Pres.subject-reductions N.wf-empty hZ Z-forward)) (CD.beta-rounds 4 refl)
    hv : N.Typ N.empty (P.expand v) (Values.values a b (P.expand Z))
    hv = Values.retarget {a = a} {b = b} {z = (suc d)} {Z = P.expand Z} {Z′ = Z-normal} {v = P.expand v} hZ Z-forward
      (P.retype-forward {t = v} N.wf-empty (_ , Inputs.Build.Function.typed a b c) v-normal-typed v-forward)
    module Type where
      rank = max (suc k) (suc d)
      code : P.Code zero
      code = Classifier.Build.code a b (suc d) k Z G v hZ hG hv
      classifier = Meta.sort₂ a b rank
      typed : N.Typ N.empty (P.expand code) classifier
      typed = Classifier.Build.typed a b (suc d) k Z G v hZ hG hv
      normal : N.Term zero
      normal = R.rounds 4 (ClassifierAlgebra.normal a b Z-normal G-normal)
      readback : R.Steps (ClassifierAlgebra.normal a b (P.expand Z) (P.expand G)) normal
      readback = R.steps-trans
        (Classifier.normal-steps a b {Z = P.expand Z} {Z′ = Z-normal} {D = P.expand G} {D′ = G-normal} Z-forward G-forward)
        (R.rounds-sound 4 (ClassifierAlgebra.normal a b Z-normal G-normal))
      forward : R.Steps (P.expand code) normal
      forward = R.steps-trans
        (Classifier.Build.forward a b (suc d) k Z G v hZ hG hv) readback
    code : P.Code zero
    code = Readback.Build.code a b (suc d) k Z G v hZ hG hv
    normal : N.Term zero
    normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
      (R.lam Cdom (R.lam (R.pi (R.var (fsuc (fsuc fzero))) (R.U r))
        (R.pi (R.var (fsuc (fsuc (fsuc fzero)))) (R.app (R.var (fsuc fzero)) (R.var fzero))))))
    classifier : N.Term zero
    classifier = R.pi (R.U a) (R.pi (R.pi (R.var fzero) (R.U b))
      (R.pi Cdom (R.pi (R.pi (R.var (fsuc (fsuc fzero))) (R.U r)) (R.U s))))
    normal-typed : N.Typ N.empty normal classifier
    normal-typed = wrap (N.abstraction (N.product (N.lookup-var (fsuc (fsuc fzero))) (N.universe r))
      (N.product (N.lookup-var (fsuc (fsuc (fsuc fzero))))
        (N.application (N.lookup-var (fsuc fzero)) (N.lookup-var fzero))))
    readback : R.Steps (A.Shape.normal a b (suc d) k (P.expand G) (P.expand v)) normal
    readback = R.steps-trans (V.normal-steps a b (suc d) k {D = P.expand G} {D′ = G-normal} {v = P.expand v} {v′ = v-normal} G-forward v-forward)
      (R.rounds-sound 4 (A.Shape.normal a b (suc d) k G-normal v-normal))
    forward : R.Steps (P.expand code) normal
    forward = Readback.Build.forward a b (suc d) k Z G v hZ hG hv {target = normal} readback
    typed : N.Typ N.empty (P.expand code) classifier
    typed = Readback.Build.typed a b (suc d) k Z G v hZ hG hv {target = normal} {T = classifier} normal-typed readback
