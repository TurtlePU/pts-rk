{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralDoubleVaryingValue where

open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralDoubleKApply as K
import NativeLiteralDoubleVaryingAlgebra as Algebra
import NativeLiteralDoubleMap as Map
import NativeLiteralDoubleApplyInstance as Apply
import NativeLiteralSProductMetadata as Meta
import NativeLiteralConstantDomain as CD
import NativeTyping as N
import NativePreservation as Pres
import NativeConfluence as Conf
import DependentCombinatoryReadback as Read
import BoundedReduction as R

values : Nat → Nat → N.Term zero → N.Term zero
values a b Z = R.pi (R.U a) (R.pi (R.pi (R.var fzero) (R.U b))
  (R.app (R.app (R.shift (R.shift Z)) (R.var (fsuc fzero))) (R.var fzero)))

at₂-steps : {f g : N.Term zero} → R.Steps f g → R.Steps (Algebra.at₂ f) (Algebra.at₂ g)
at₂-steps p = R.steps-app (R.steps-app (Read.rename-steps fsuc (Read.rename-steps fsuc p)) R.done) R.done
normal-steps : (a b z t : Nat) {D D′ v v′ : N.Term zero}
  → R.Steps D D′ → R.Steps v v′
  → R.Steps (Algebra.Shape.normal a b z t D v) (Algebra.Shape.normal a b z t D′ v′)
normal-steps a b z t p q = R.steps-lam R.done (R.steps-lam R.done
  (R.steps-lam (at₂-steps p) (Read.rename-steps fsuc (at₂-steps q))))

module Build (a b z t : Nat) (Z D v : P.Code zero)
  (hZ : N.Typ N.empty (P.expand Z) (Map.input a b (R.U z)))
  (hD : N.Typ N.empty (P.expand D) (Map.input a b (R.U t)))
  (hv : N.Typ N.empty (P.expand v) (values a b (P.expand Z))) where
  r4 = suc (max z t)
  r5 = max (suc t) z
  X Y : P.Code zero
  X = P.universe a
  Y = P.atom (At.I6 a b)
  module C where
    code = K.Build.code a b z t Z D hZ hD K.k5
    typed = K.Build.typed a b z t Z D hZ hD K.k5
    normal = K.Build.normal a b z t Z D hZ hD K.k5
    forward = K.Build.forward a b z t Z D hZ hD K.k5
  module F where
    code = K.Build.code a b z t Z D hZ hD K.k1
    typed = K.Build.typed a b z t Z D hZ hD K.k1
    normal = K.Build.normal a b z t Z D hZ hD K.k1
    forward = K.Build.forward a b z t Z D hZ hD K.k1
  module HC where
    inner = K.Build.code a b z t Z D hZ hD (K.k17 r5)
    inner-typed = N.conversion (K.Build.typed a b z t Z D hZ hD (K.k17 r5))
      (Meta.sort₂-typed a b (suc z)) (CD.beta-rounds 8 refl)
    code = Meta.Fold.code a b (suc z) inner
    typed = Meta.Fold.typed a b (suc z) inner inner-typed
    normal = Meta.folded a b (K.Build.normal a b z t Z D hZ hD (K.k17 r5))
    forward = Meta.Fold.forward a b (suc z) inner (K.Build.forward a b z t Z D hZ hD (K.k17 r5))
  module HF where
    inner = K.Build.code a b z t Z D hZ hD K.k4
    inner-typed = N.conversion (K.Build.typed a b z t Z D hZ hD K.k4)
      (Meta.sort₂-typed a b r4) (CD.beta-rounds 8 refl)
    code = Meta.Fold.code a b r4 inner
    typed = Meta.Fold.typed a b r4 inner inner-typed
    normal = Meta.folded a b (K.Build.normal a b z t Z D hZ hD K.k4)
    forward = Meta.Fold.forward a b r4 inner (K.Build.forward a b z t Z D hZ hD K.k4)
  module HG where
    code = Meta.Fold.code a b z Z
    typed = Meta.Fold.typed a b z Z hZ
    normal = Meta.folded a b (P.expand Z)
    forward = Meta.Fold.forward a b z Z R.done

  module Target = Apply.Targets zero (suc a) z r5 (P.expand X) (P.expand Y) (P.expand Z) C.normal F.normal (P.expand v)
  hX = N.universe {Γ = N.empty} a
  hY = At.scheme-typed N.empty (At.I6 a b)
  hB = N.conversion hZ (Target.B-sorted hX hY) (CD.beta-rounds 4 refl)
  hC = N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
    (Target.C-sorted hX hY hB) (Algebra.Laws.c a b z t (P.expand Z) (P.expand D))
  hf = N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
    (Target.f-sorted hX hY hB hC) (Algebra.Laws.f a b z t (P.expand Z) (P.expand D))
  hg = N.conversion hv (Target.g-sorted hX hY hB) (Algebra.Laws.g a b z t (P.expand Z) (P.expand D))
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
    (N.beta-trans (Conf.steps-beta HG.forward) (Algebra.Laws.hg a b z t (P.expand Z) (P.expand D)))
  code = Apply.Instance.code zero (suc a) z r5 (P.expand X) (P.expand Y) (P.expand Z) C.normal F.normal (P.expand v)
    native pX pY pB pC pf pg hc hf′ hg′
  classifier = Target.classifier
  typed : N.Typ N.empty (P.expand code) classifier
  typed = Apply.Instance.typed zero (suc a) z r5 (P.expand X) (P.expand Y) (P.expand Z) C.normal F.normal (P.expand v)
    native pX pY pB pC pf pg hc hf′ hg′
  normal = Algebra.Shape.normal a b z t (P.expand D) (P.expand v)
  forward : R.Steps (P.expand code) normal
  forward = R.steps-trans
    (Apply.Instance.forward zero (suc a) z r5 (P.expand X) (P.expand Y) (P.expand Z) C.normal F.normal (P.expand v)
      native pX pY pB pC pf pg hc hf′ hg′)
    (Algebra.Laws.forward a b z t (P.expand Z) (P.expand D) (P.expand v))
