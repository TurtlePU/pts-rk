{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSCompositionThirdTable where

open import PTSPrelude
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralSCompositionSecondTable as Previous
import NativeLiteralSCompositionConstants as Constants
import NativeLiteralSProductFirstTable as First
import NativeLiteralSProductMetadata as Meta
import NativeLiteralDoubleApplyInstance as Apply
import NativeLiteralConstantDomain as CD
import NativeTyping as N
import NativePreservation as Pres
import NativeConfluence as Conf
import BoundedReduction as R

data Prefix : Set where
  s1 s6 s7 : Prefix
  s22 : Nat → Prefix

module Indices (k a : Nat) where
  module I = First.Indices k a
  head : Prefix → Previous.Prefix
  head s1 = Previous.s1
  head s6 = Previous.s6
  head s7 = Previous.s7
  head (s22 q) = Previous.s22 q
  body : Prefix → Previous.Prefix
  body s1 = Previous.s6
  body s6 = Previous.s17 I.r4
  body s7 = Previous.s22 I.r5
  body (s22 q) = Previous.s17 I.m54
  meta : Prefix → Previous.Prefix
  meta s1 = Previous.s5
  meta s6 = Previous.s16 I.r4
  meta s7 = Previous.s21 I.r5
  meta (s22 q) = Previous.s16 I.m54
  rank : Prefix → Nat
  rank s1 = I.r4
  rank s6 = zero
  rank s7 = I.m54
  rank (s22 q) = zero
  meta-rank : Prefix → Nat
  meta-rank s1 = I.r3
  meta-rank s6 = I.m43
  meta-rank s7 = I.m53
  meta-rank (s22 q) = I.m43

module Data (a b c : Nat) (tag : Prefix) where
  k = max (suc a) (suc b)
  d = suc a
  rB = max (suc k) (suc d)
  rC = Indices.rank k a tag
  X Y : P.Code zero
  X = P.universe a
  Y = P.atom (At.I6 a b)
  module B where
    code = Constants.Build.F.Type.code a b c
    typed = Constants.Build.F.Type.typed a b c
    normal = Constants.Build.F.Type.normal a b c
    forward = Constants.Build.F.Type.forward a b c
  module C where
    tag′ = Indices.body k a tag
    code = Previous.Build.code a b c tag′
    typed = Previous.Build.typed a b c tag′
    normal = Previous.Build.normal a b c tag′
    forward = Previous.Build.forward a b c tag′
  module F where
    tag′ = Indices.head k a tag
    code = Previous.Build.code a b c tag′
    typed = Previous.Build.typed a b c tag′
    normal = Previous.Build.normal a b c tag′
    forward = Previous.Build.forward a b c tag′
  module G where
    code = Constants.Build.F.code a b c
    typed = Constants.Build.F.typed a b c
    normal = Constants.Build.F.normal a b c
    forward = Constants.Build.F.forward a b c
  module HC where
    rank = First.Indices.m43 k a
    inner = Previous.Build.code a b c (Previous.s16 rC)
    inner-typed = N.conversion (Previous.Build.typed a b c (Previous.s16 rC))
      (Meta.sort₂-typed a b rank) (CD.beta-rounds 64 refl)
    code = Meta.Fold.code a b rank inner
    typed = Meta.Fold.typed a b rank inner inner-typed
    normal = Meta.folded a b (Previous.Build.normal a b c (Previous.s16 rC))
    forward = Meta.Fold.forward a b rank inner (Previous.Build.forward a b c (Previous.s16 rC))
  module HF where
    rank = Indices.meta-rank k a tag
    tag′ = Indices.meta k a tag
    inner = Previous.Build.code a b c tag′
    inner-normal = Previous.Build.normal a b c tag′
    inner-forward = Previous.Build.forward a b c tag′
  module HG where
    code = Meta.Fold.code a b rB B.code
    typed = Meta.Fold.typed a b rB B.code B.typed
    normal = Meta.folded a b B.normal
    forward = Meta.Fold.forward a b rB B.code B.forward
  module T = Apply.Targets zero d rB rC (P.expand X) (P.expand Y) B.normal C.normal F.normal G.normal
  hX = N.universe {Γ = N.empty} a
  hY = At.scheme-typed N.empty (At.I6 a b)
  hB : N.Typ N.empty B.normal T.B-type
  hB = N.conversion (Pres.subject-reductions N.wf-empty B.typed B.forward)
    (T.B-sorted hX hY) (CD.beta-rounds 64 refl)
  hg : N.Typ N.empty G.normal T.g-type
  hg = N.conversion (Pres.subject-reductions N.wf-empty G.typed G.forward)
    (T.g-sorted hX hY hB) (CD.beta-rounds 64 refl)
  hc-related : N.Beta HC.normal T.hc
  hc-related = CD.beta-rounds 64 refl
  hg-related : N.Beta HG.normal T.hg
  hg-related = CD.beta-rounds 64 refl

module Proofs (a b c : Nat) where
  hf-sorted : (tag : Prefix) → let open Data a b c tag in N.Typ N.empty (P.expand HF.inner) (Meta.sort₂ a b HF.rank)
  hf-sorted s1 = let open Data a b c s1 in N.conversion (Previous.Build.typed a b c HF.tag′) (Meta.sort₂-typed a b HF.rank) (CD.beta-rounds 64 refl)
  hf-sorted s6 = let open Data a b c s6 in N.conversion (Previous.Build.typed a b c HF.tag′) (Meta.sort₂-typed a b HF.rank) (CD.beta-rounds 64 refl)
  hf-sorted s7 = let open Data a b c s7 in N.conversion (Previous.Build.typed a b c HF.tag′) (Meta.sort₂-typed a b HF.rank) (CD.beta-rounds 64 refl)
  hf-sorted (s22 q) = let open Data a b c (s22 q) in N.conversion (Previous.Build.typed a b c HF.tag′) (Meta.sort₂-typed a b HF.rank) (CD.beta-rounds 64 refl)

  hf-related : (tag : Prefix) → let open Data a b c tag in N.Beta (Meta.folded a b HF.inner-normal) T.hf
  hf-related s1 = let open Data a b c s1 in CD.beta-rounds 64 refl
  hf-related s6 = let open Data a b c s6 in CD.beta-rounds 64 refl
  hf-related s7 = let open Data a b c s7 in CD.beta-rounds 64 refl
  hf-related (s22 q) = let open Data a b c (s22 q) in CD.beta-rounds 64 refl

  hC : (tag : Prefix) → let open Data a b c tag in N.Typ N.empty C.normal T.C-type
  hC s1 = let open Data a b c s1 in N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
      (T.C-sorted hX hY hB) (CD.beta-rounds 64 refl)
  hC s6 = let open Data a b c s6 in N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
      (T.C-sorted hX hY hB) (CD.beta-rounds 64 refl)
  hC s7 = let open Data a b c s7 in N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
      (T.C-sorted hX hY hB) (CD.beta-rounds 64 refl)
  hC (s22 q) = let open Data a b c (s22 q) in N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
      (T.C-sorted hX hY hB) (CD.beta-rounds 64 refl)

  hf : (tag : Prefix) → let open Data a b c tag in N.Typ N.empty F.normal T.f-type
  hf s1 = let open Data a b c s1 in N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
      (T.f-sorted hX hY hB (hC s1)) (CD.beta-rounds 64 refl)
  hf s6 = let open Data a b c s6 in N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
      (T.f-sorted hX hY hB (hC s6)) (CD.beta-rounds 64 refl)
  hf s7 = let open Data a b c s7 in N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
      (T.f-sorted hX hY hB (hC s7)) (CD.beta-rounds 64 refl)
  hf (s22 q) = let open Data a b c (s22 q) in N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
      (T.f-sorted hX hY hB (hC (s22 q))) (CD.beta-rounds 64 refl)

module Build (a b c : Nat) (tag : Prefix) where
  open Data a b c tag
  hC = Proofs.hC a b c tag
  hf = Proofs.hf a b c tag
  native = T.native-inputs hX hY hB hC hf hg
  pX = Apply.forward-program X (_ , hX) R.done
  pY = Apply.forward-program Y (_ , hY) R.done
  pB = Apply.forward-program B.code (_ , B.typed) B.forward
  pC = Apply.forward-program C.code (_ , C.typed) C.forward
  pf = Apply.forward-program F.code (_ , F.typed) F.forward
  pg = Apply.forward-program G.code (_ , G.typed) G.forward
  hc = Apply.converted-program HC.code (_ , HC.typed) (N.beta-trans (Conf.steps-beta HC.forward) hc-related)
  hf′ = Apply.converted-program (Meta.Fold.code a b HF.rank HF.inner)
    (_ , Meta.Fold.typed a b HF.rank HF.inner (Proofs.hf-sorted a b c tag))
    (N.beta-trans (Conf.steps-beta (Meta.Fold.forward a b HF.rank HF.inner HF.inner-forward)) (Proofs.hf-related a b c tag))
  hg′ = Apply.converted-program HG.code (_ , HG.typed) (N.beta-trans (Conf.steps-beta HG.forward) hg-related)
  code = Apply.Instance.code zero d rB rC (P.expand X) (P.expand Y) B.normal C.normal F.normal G.normal native pX pY pB pC pf pg hc hf′ hg′
  classifier = T.classifier
  typed = Apply.Instance.typed zero d rB rC (P.expand X) (P.expand Y) B.normal C.normal F.normal G.normal native pX pY pB pC pf pg hc hf′ hg′
  normal = T.normal
  forward = Apply.Instance.forward zero d rB rC (P.expand X) (P.expand Y) B.normal C.normal F.normal G.normal native pX pY pB pC pf pg hc hf′ hg′
