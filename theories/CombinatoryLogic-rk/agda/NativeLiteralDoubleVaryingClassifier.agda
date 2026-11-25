{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralDoubleVaryingClassifier where

open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralDoubleKApply as K
import NativeLiteralDoubleClassifierAlgebra as Algebra
import NativeLiteralDoubleVaryingAlgebra as VAlg
import NativeLiteralDoubleValues as Values
import NativeLiteralDoubleVaryingValue as Value
import NativeSubstitution as Sub
import NativeLiteralDoubleMap as Map
import NativeLiteralDoubleApplyInstance as Apply
import NativeLiteralSProductMetadata as Meta
import NativeLiteralConstantDomain as CD
import NativeTyping as N
import NativePreservation as Pres
import NativeConfluence as Conf
import DependentCombinatoryReadback as Read
import BoundedReduction as R

normal-steps : (a b : Nat) {Z Z′ D D′ : N.Term zero}
  → R.Steps Z Z′ → R.Steps D D′
  → R.Steps (Algebra.normal a b Z D) (Algebra.normal a b Z′ D′)
normal-steps a b p q = R.steps-lam R.done (R.steps-lam R.done
  (R.steps-pi (Value.at₂-steps q) (Read.rename-steps fsuc (Value.at₂-steps p))))

module Build (a b z t : Nat) (Z D v : P.Code zero)
  (hZ : N.Typ N.empty (P.expand Z) (Map.input a b (R.U z)))
  (hD : N.Typ N.empty (P.expand D) (Map.input a b (R.U t)))
  (hv : N.Typ N.empty (P.expand v) (Value.values a b (P.expand Z))) where
  r4 = suc (max z t)
  r5 = max (suc t) z
  X Y : P.Code zero
  X = P.universe a
  Y = P.atom (At.I6 a b)
  module C where
    code = K.Build.code a b z t Z D hZ hD (K.k18 r5)
    typed = K.Build.typed a b z t Z D hZ hD (K.k18 r5)
    normal = K.Build.normal a b z t Z D hZ hD (K.k18 r5)
    forward = K.Build.forward a b z t Z D hZ hD (K.k18 r5)
  module F where
    code = K.Build.code a b z t Z D hZ hD K.k5
    typed = K.Build.typed a b z t Z D hZ hD K.k5
    normal = K.Build.normal a b z t Z D hZ hD K.k5
    forward = K.Build.forward a b z t Z D hZ hD K.k5
  module HC where
    inner = K.Build.code a b z t Z D hZ hD (K.k17 zero)
    inner-typed = N.conversion (K.Build.typed a b z t Z D hZ hD (K.k17 zero))
      (Meta.sort₂-typed a b (suc z)) (CD.beta-rounds 8 refl)
    code = Meta.Fold.code a b (suc z) inner
    typed = Meta.Fold.typed a b (suc z) inner inner-typed
    normal = Meta.folded a b (K.Build.normal a b z t Z D hZ hD (K.k17 zero))
    forward = Meta.Fold.forward a b (suc z) inner (K.Build.forward a b z t Z D hZ hD (K.k17 zero))
  module HF where
    inner = K.Build.code a b z t Z D hZ hD (K.k17 r5)
    inner-typed = N.conversion (K.Build.typed a b z t Z D hZ hD (K.k17 r5))
      (Meta.sort₂-typed a b (suc z)) (CD.beta-rounds 8 refl)
    code = Meta.Fold.code a b (suc z) inner
    typed = Meta.Fold.typed a b (suc z) inner inner-typed
    normal = Meta.folded a b (K.Build.normal a b z t Z D hZ hD (K.k17 r5))
    forward = Meta.Fold.forward a b (suc z) inner (K.Build.forward a b z t Z D hZ hD (K.k17 r5))
  module HG where
    code = Meta.Fold.code a b z Z
    typed = Meta.Fold.typed a b z Z hZ
    normal = Meta.folded a b (P.expand Z)
    forward = Meta.Fold.forward a b z Z R.done

  module Target = Apply.Targets zero (suc a) z zero (P.expand X) (P.expand Y) (P.expand Z) C.normal F.normal (P.expand v)
  hX = N.universe {Γ = N.empty} a
  hY = At.scheme-typed N.empty (At.I6 a b)
  hB = N.conversion hZ (Target.B-sorted hX hY) (CD.beta-rounds 4 refl)
  hC = N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
    (Target.C-sorted hX hY hB) (Algebra.Laws.c a b z t (P.expand Z) (P.expand D))
  hf = N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
    (Target.f-sorted hX hY hB hC) (Algebra.Laws.f a b z t (P.expand Z) (P.expand D))
  hg = N.conversion hv (Target.g-sorted hX hY hB) (VAlg.Laws.g a b z t (P.expand Z) (P.expand D))
  native = Target.native-inputs hX hY hB hC hf hg
  pX = Apply.forward-program X (_ , hX) R.done
  pY = Apply.forward-program Y (_ , hY) R.done
  pB = Apply.forward-program Z (_ , hZ) R.done
  pC = Apply.forward-program C.code (_ , C.typed) C.forward
  pf = Apply.forward-program F.code (_ , F.typed) F.forward
  pg = Apply.forward-program v (_ , hv) R.done
  hc : Apply.Convertible Target.hc
  hc = Apply.converted-program HC.code (_ , HC.typed)
    (N.beta-trans (Conf.steps-beta HC.forward) (Algebra.Laws.hc a b z t (P.expand Z) (P.expand D)))
  hf′ : Apply.Convertible Target.hf
  hf′ = Apply.converted-program HF.code (_ , HF.typed)
    (N.beta-trans (Conf.steps-beta HF.forward) (Algebra.Laws.hf a b z t (P.expand Z) (P.expand D)))
  hg′ : Apply.Convertible Target.hg
  hg′ = Apply.converted-program HG.code (_ , HG.typed)
    (N.beta-trans (Conf.steps-beta HG.forward) (VAlg.Laws.hg a b z t (P.expand Z) (P.expand D)))
  code = Apply.Instance.code zero (suc a) z zero (P.expand X) (P.expand Y) (P.expand Z) C.normal F.normal (P.expand v)
    native pX pY pB pC pf pg hc hf′ hg′
  preliminary : N.Typ N.empty (P.expand code) Target.classifier
  preliminary = Apply.Instance.typed zero (suc a) z zero (P.expand X) (P.expand Y) (P.expand Z) C.normal F.normal (P.expand v)
    native pX pY pB pC pf pg hc hf′ hg′
  normal = Algebra.normal a b (P.expand Z) (P.expand D)
  forward : R.Steps (P.expand code) normal
  forward = R.steps-trans
    (Apply.Instance.forward zero (suc a) z zero (P.expand X) (P.expand Y) (P.expand Z) C.normal F.normal (P.expand v)
      native pX pY pB pC pf pg hc hf′ hg′)
    (Algebra.Laws.forward a b z t (P.expand Z) (P.expand D) (P.expand v))
  classifier = Meta.sort₂ a b r5
  normal-typed : N.Typ N.empty normal classifier
  normal-typed = N.abstraction (N.universe a)
    (N.abstraction (N.product (N.lookup-var fzero) (N.universe b))
      (N.product (Values.at₂-typed hD) (Sub.weakening (Values.at₂-typed hZ))))
  typed : N.Typ N.empty (P.expand code) classifier
  typed = P.retype-forward {t = code} N.wf-empty (_ , preliminary) normal-typed forward
