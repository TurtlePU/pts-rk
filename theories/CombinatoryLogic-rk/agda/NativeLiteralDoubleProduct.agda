{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralDoubleProduct where

open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralDoubleProductAlgebra as Algebra
import NativeLiteralDoubleVaryingAlgebra as Shape
import NativeLiteralDoubleVaryingValue as Value
import NativeLiteralDoubleValueReadback as ValueReadback
import NativeLiteralDoubleValues as Values
import NativeLiteralDoubleConstant as Constant
import NativeLiteralDoubleTypeMap as TypeMap
import NativeLiteralDoubleMap as Map
import NativeLiteralDependentComposition as Dep
import NativeLiteralDoubleApplyInstance as Apply
import NativeLiteralSProductMetadata as Meta
import NativeLiteralConstantDomain as CD
import NativeTyping as N
import NativeSubstitution as Sub
import NativePreservation as Pres
import NativeConfluence as Conf
import DependentCombinatoryReadback as Read
import BoundedReduction as R

normal-steps : (a b d e : Nat) {D D′ F F′ : N.Term zero}
  → R.Steps D D′ → R.Steps F F′
  → R.Steps (Algebra.Shape.target a b d e D F) (Algebra.Shape.target a b d e D′ F′)
normal-steps a b d e p q = R.steps-lam R.done (R.steps-lam R.done
  (R.steps-pi (Value.at₂-steps p) (R.steps-app (Read.rename-steps fsuc (Value.at₂-steps q)) R.done)))

module Build (a b d e : Nat) (D G : P.Code zero)
  (hD : N.Typ N.empty (P.expand D) (Meta.sort₂ a b d))
  (hG : N.Typ N.empty (P.expand G) (Algebra.Shape.g-source a b d e (P.expand D))) where
  r = max (suc d) e
  X Y : P.Code zero
  X = P.universe a
  Y = P.atom (At.I6 a b)
  module B where
    h = P.atom {n = zero} (At.I6 d e)
    hh = At.scheme-typed N.empty (At.I6 d e)
    code = TypeMap.Build.code a b d (suc d) h D hh hD
    typed = TypeMap.Build.typed a b d (suc d) h D hh hD
    normal = TypeMap.Build.normal a b d (suc d) h D hh hD
    forward = TypeMap.Build.forward a b d (suc d) h D hh hD
    normal-typed = Pres.subject-reductions N.wf-empty typed forward
  module F where
    domain family head : P.Code zero
    domain = P.universe d
    family = P.atom {n = zero} (At.P3 d e r)
    head = P.atom {n = zero} (At.P1 d e)
    family-typed = At.scheme-typed N.empty (At.P3 d e r)
    head-typed = N.conversion (At.scheme-typed N.empty (At.P1 d e))
      (Dep.family-sorted (N.universe d) family-typed) (CD.beta-rounds 2 refl)
    code = Map.Instance.code a b zero (suc (suc d)) domain family head D
    typed = Map.Instance.typed a b zero (suc (suc d)) domain family head D
      (N.universe d) family-typed head-typed hD
    normal = Map.Instance.normal a b zero (suc (suc d)) domain family head D
    forward = Map.Instance.forward a b zero (suc (suc d)) domain family head D
  module Z where
    code = Constant.Instance.code a b zero (P.universe zero) (P.universe zero)
    typed = Constant.Instance.typed a b zero (P.universe zero) (P.universe zero) (N.universe zero) (N.universe zero)
    normal = Constant.Instance.normal a b zero (P.universe zero) (P.universe zero)
    forward = Constant.Instance.forward a b zero (P.universe zero) (P.universe zero)
    normal-typed = Pres.subject-reductions N.wf-empty typed forward
  module V where
    code = Constant.Instance.code a b zero (P.universe zero) (P.universe r)
    typed = Constant.Instance.typed a b zero (P.universe zero) (P.universe r) (N.universe zero) (N.universe r)
    normal = Constant.Instance.normal a b zero (P.universe zero) (P.universe r)
    forward = Constant.Instance.forward a b zero (P.universe zero) (P.universe r)
    normal-typed = Pres.subject-reductions N.wf-empty typed forward
    retargeted = Values.retarget Z.typed Z.forward
      (N.conversion typed (Values.values-sorted Z.normal-typed) (CD.beta-rounds 4 refl))
  module C where
    code = ValueReadback.Build.code a b zero (suc d) Z.code B.code V.code Z.typed B.typed V.retargeted
    normal = Algebra.Shape.C a b d e (P.expand D)
    forward : R.Steps (P.expand code) normal
    forward = ValueReadback.Build.forward a b zero (suc d) Z.code B.code V.code Z.typed B.typed V.retargeted {target = normal}
      (Value.normal-steps a b zero (suc d)
        {D = P.expand B.code} {D′ = B.normal} {v = P.expand V.code} {v′ = V.normal} B.forward V.forward)
    normal-typed : N.Typ N.empty normal (Algebra.Shape.c-source a b d e (P.expand D))
    normal-typed = N.abstraction (N.universe a)
      (N.abstraction (N.product (N.lookup-var fzero) (N.universe b))
        (N.abstraction (Values.at₂-typed B.normal-typed) (Sub.weakening (Values.at₂-typed V.normal-typed))))
    typed = ValueReadback.Build.typed a b zero (suc d) Z.code B.code V.code Z.typed B.typed V.retargeted {target = normal} {T = Algebra.Shape.c-source a b d e (P.expand D)}
      normal-typed (Value.normal-steps a b zero (suc d)
        {D = P.expand B.code} {D′ = B.normal} {v = P.expand V.code} {v′ = V.normal} B.forward V.forward)
  module HF where
    h = P.atom {n = zero} (At.P3 d e r)
    hh = At.scheme-typed N.empty (At.P3 d e r)
    rank = suc (suc d)
    inner = TypeMap.Build.code a b d rank h D hh hD
    inner-typed = TypeMap.Build.typed a b d rank h D hh hD
    inner-normal = TypeMap.Build.normal a b d rank h D hh hD
    inner-forward = TypeMap.Build.forward a b d rank h D hh hD
    code = Meta.Fold.code a b rank inner
    typed = Meta.Fold.typed a b rank inner inner-typed
    normal = Meta.folded a b inner-normal
    forward = Meta.Fold.forward a b rank inner inner-forward
  module HC where
    h = P.atom {n = zero} (At.P3 d e zero)
    hh = At.scheme-typed N.empty (At.P3 d e zero)
    rank = suc (suc d)
    inner = TypeMap.Build.code a b d rank h D hh hD
    inner-typed = TypeMap.Build.typed a b d rank h D hh hD
    inner-normal = TypeMap.Build.normal a b d rank h D hh hD
    inner-forward = TypeMap.Build.forward a b d rank h D hh hD
    code = Meta.Fold.code a b rank inner
    typed = Meta.Fold.typed a b rank inner inner-typed
    normal = Meta.folded a b inner-normal
    forward = Meta.Fold.forward a b rank inner inner-forward
  module HG where
    code = Meta.Fold.code a b (suc d) B.code
    typed = Meta.Fold.typed a b (suc d) B.code B.typed
    normal = Meta.folded a b B.normal
    forward = Meta.Fold.forward a b (suc d) B.code B.forward
  module T = Apply.Targets zero (suc a) (suc d) zero (P.expand X) (P.expand Y) B.normal C.normal F.normal (P.expand G)
  hX = N.universe {Γ = N.empty} a
  hY = At.scheme-typed N.empty (At.I6 a b)
  hB = N.conversion B.normal-typed (T.B-sorted hX hY) (CD.beta-rounds 4 refl)
  hC = N.conversion C.normal-typed (T.C-sorted hX hY hB) (Algebra.Laws.c a b d e (P.expand D))
  hf = N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
    (T.f-sorted hX hY hB hC) (Algebra.Laws.f a b d e (P.expand D))
  hg = N.conversion hG (T.g-sorted hX hY hB) (Algebra.Laws.g a b d e (P.expand D))
  native = T.native-inputs hX hY hB hC hf hg
  pX = Apply.forward-program X (_ , hX) R.done
  pY = Apply.forward-program Y (_ , hY) R.done
  pB = Apply.forward-program B.code (_ , B.typed) B.forward
  pC = Apply.forward-program C.code (_ , C.typed) C.forward
  pf = Apply.forward-program F.code (_ , F.typed) F.forward
  pg = Apply.forward-program G (_ , hG) R.done
  hc = Apply.converted-program HC.code (_ , HC.typed)
    (N.beta-trans (Conf.steps-beta HC.forward) (Algebra.Laws.hc a b d e (P.expand D)))
  hf′ = Apply.converted-program HF.code (_ , HF.typed)
    (N.beta-trans (Conf.steps-beta HF.forward) (Algebra.Laws.hf a b d e (P.expand D)))
  hg′ = Apply.converted-program HG.code (_ , HG.typed)
    (N.beta-trans (Conf.steps-beta HG.forward) (Algebra.Laws.hg a b d e (P.expand D)))
  code = Apply.Instance.code zero (suc a) (suc d) zero (P.expand X) (P.expand Y) B.normal C.normal F.normal (P.expand G)
    native pX pY pB pC pf pg hc hf′ hg′
  preliminary = Apply.Instance.typed zero (suc a) (suc d) zero (P.expand X) (P.expand Y) B.normal C.normal F.normal (P.expand G)
    native pX pY pB pC pf pg hc hf′ hg′
  normal = Algebra.Shape.target a b d e (P.expand D) (P.expand G)
  forward : R.Steps (P.expand code) normal
  forward = R.steps-trans (Apply.Instance.forward zero (suc a) (suc d) zero (P.expand X) (P.expand Y) B.normal C.normal F.normal (P.expand G)
    native pX pY pB pC pf pg hc hf′ hg′) (Algebra.Laws.forward a b d e (P.expand D) (P.expand G))
  typed : N.Typ N.empty (P.expand code) (Meta.sort₂ a b r)
  typed = N.conversion preliminary (Meta.sort₂-typed a b r) (CD.beta-rounds 16 refl)
