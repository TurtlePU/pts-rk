{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSThirdDomain where

open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import CatalogueBasis as Basis
import CatalogueStages as St
import NativeCatalogueTelescope as Telescope
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralSCompositionStart as Start
import NativeLiteralSCompositionThirdTable as Previous
import NativeLiteralSCompositionConstants as Constants
import NativeLiteralSProductOperator as Operator
import NativeLiteralSProductFirstTable as First
import NativeLiteralSProductMetadata as Meta
import NativeLiteralDoubleProduct as Product
import NativeLiteralDoubleProductAlgebra as ProductAlgebra
import NativeLiteralDoubleProductInput as Input
import NativeLiteralDoubleApplyInstance as Apply
import NativeLiteralReplacement as Replacement
import NativeLiteralConstantDomain as CD
import NativeTyping as N
import NativePreservation as Pres
import NativeConfluence as Conf
import BoundedReduction as R

module Data (a b c : Nat) where
  k = max (suc a) (suc b)
  d = suc a
  rB = max (suc k) d
  rC = First.Indices.r5 k a
  X Y : P.Code zero
  X = P.universe a
  Y = P.atom (At.I6 a b)
  module B where
    D = Start.Build.G a b c First.s1
    hD = Start.Build.hG a b c First.s1
    source = Start.Build.source a b c First.s1
    source-forward = Start.Build.source-forward a b c First.s1
    F = Constants.Build.B.code a b c
    F-source = Constants.Build.B.normal a b c
    F-forward = Constants.Build.B.forward a b c
    source-typed = Pres.subject-reductions N.wf-empty hD source-forward
    hF = Input.retarget {a = a} {b = b} {d = k} {e = d} {D = P.expand D} {D′ = source} {F = P.expand F} hD source-forward
      (N.conversion (Constants.Build.B.typed a b c) (Input.input-sorted {e = d} source-typed) (CD.beta-rounds 8 refl))
    code = Product.Build.code a b k d D F hD hF
    typed = Product.Build.typed a b k d D F hD hF
    intermediate = ProductAlgebra.Shape.target a b k d source F-source
    normal = R.rounds 16 intermediate
    forward : R.Steps (P.expand code) normal
    forward = R.steps-trans (Product.Build.forward a b k d D F hD hF)
      (R.steps-trans (Product.normal-steps a b k d {D = P.expand D} {D′ = source} {F = P.expand F} {F′ = F-source} source-forward F-forward) (R.rounds-sound 16 intermediate))
  module C where
    code = Previous.Build.code a b c Previous.s7
    typed = Previous.Build.typed a b c Previous.s7
    normal = Previous.Build.normal a b c Previous.s7
    forward = Previous.Build.forward a b c Previous.s7
  module F where
    code = Previous.Build.code a b c Previous.s1
    typed = Previous.Build.typed a b c Previous.s1
    normal = Previous.Build.normal a b c Previous.s1
    forward = Previous.Build.forward a b c Previous.s1
  module G where
    code = Operator.Build.code a b c
    typed = Operator.Build.typed a b c
    normal = Operator.Build.normal a b c
    forward = Operator.Build.forward a b c
  module HC where
    rank = First.Indices.m54 k a
    inner = Previous.Build.code a b c (Previous.s22 rC)
    inner-typed = N.conversion (Previous.Build.typed a b c (Previous.s22 rC))
      (Meta.sort₂-typed a b rank) (CD.beta-rounds 64 refl)
    code = Meta.Fold.code a b rank inner
    typed = Meta.Fold.typed a b rank inner inner-typed
    normal = Meta.folded a b (Previous.Build.normal a b c (Previous.s22 rC))
    forward = Meta.Fold.forward a b rank inner (Previous.Build.forward a b c (Previous.s22 rC))
  module HF where
    rank = First.Indices.r4 k a
    inner = Previous.Build.code a b c Previous.s6
    inner-typed = N.conversion (Previous.Build.typed a b c Previous.s6)
      (Meta.sort₂-typed a b rank) (CD.beta-rounds 64 refl)
    code = Meta.Fold.code a b rank inner
    typed = Meta.Fold.typed a b rank inner inner-typed
    normal = Meta.folded a b (Previous.Build.normal a b c Previous.s6)
    forward = Meta.Fold.forward a b rank inner (Previous.Build.forward a b c Previous.s6)
  module HG where
    code = Meta.Fold.code a b rB B.code
    typed = Meta.Fold.typed a b rB B.code B.typed
    normal = Meta.folded a b B.normal
    forward = Meta.Fold.forward a b rB B.code B.forward
  module T = Apply.Targets zero d rB rC (P.expand X) (P.expand Y) B.normal C.normal F.normal G.normal
  hX = N.universe {Γ = N.empty} a
  hY = At.scheme-typed N.empty (At.I6 a b)
  hB = N.conversion (Pres.subject-reductions N.wf-empty B.typed B.forward)
    (T.B-sorted hX hY) (CD.beta-rounds 64 refl)
  hC = N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
    (T.C-sorted hX hY hB) (CD.beta-rounds 64 refl)
  hf = N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
    (T.f-sorted hX hY hB hC) (CD.beta-rounds 64 refl)
  hg = N.conversion (Pres.subject-reductions N.wf-empty G.typed G.forward)
    (T.g-sorted hX hY hB) (CD.beta-rounds 64 refl)
  native = T.native-inputs hX hY hB hC hf hg
  pX = Apply.forward-program X (_ , hX) R.done
  pY = Apply.forward-program Y (_ , hY) R.done
  pB = Apply.forward-program B.code (_ , B.typed) B.forward
  pC = Apply.forward-program C.code (_ , C.typed) C.forward
  pf = Apply.forward-program F.code (_ , F.typed) F.forward
  pg = Apply.forward-program G.code (_ , G.typed) G.forward
  hc : Apply.Convertible T.hc
  hc = Apply.converted-program HC.code (_ , HC.typed) (N.beta-trans (Conf.steps-beta HC.forward) (CD.beta-rounds 64 refl))
  hf′ : Apply.Convertible T.hf
  hf′ = Apply.converted-program HF.code (_ , HF.typed) (N.beta-trans (Conf.steps-beta HF.forward) (CD.beta-rounds 64 refl))
  hg′ : Apply.Convertible T.hg
  hg′ = Apply.converted-program HG.code (_ , HG.typed) (N.beta-trans (Conf.steps-beta HG.forward) (CD.beta-rounds 64 refl))

module Build (a b c : Nat) where
  open Data a b c
  code = Apply.Instance.code zero d rB rC (P.expand X) (P.expand Y) B.normal C.normal F.normal G.normal native pX pY pB pC pf pg hc hf′ hg′
  preliminary = Apply.Instance.typed zero d rB rC (P.expand X) (P.expand Y) B.normal C.normal F.normal G.normal native pX pY pB pC pf pg hc hf′ hg′
  scheme = St.domain-prefix (Basis.S a b c) (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero)))
  forward : R.Steps (P.expand code) (Telescope.subject scheme)
  forward = R.steps-trans (Apply.Instance.forward zero d rB rC (P.expand X) (P.expand Y) B.normal C.normal F.normal G.normal native pX pY pB pC pf pg hc hf′ hg′)
    (R.rounds-sound 64 T.normal)
  full : Replacement.Program scheme
  full = Replacement.from-open scheme code (_ , preliminary) forward
  typed : N.Typ N.empty (P.expand code) (Telescope.declared-type scheme)
  typed = P.retype-forward {t = code} N.wf-empty (_ , preliminary) (Telescope.scheme-typed N.empty scheme) forward
