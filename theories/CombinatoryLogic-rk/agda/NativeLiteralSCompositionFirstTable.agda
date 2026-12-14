{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSCompositionFirstTable where

open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralSCompositionStart as Start
import NativeLiteralSCompositionSort as Sort
import NativeLiteralSCompositionConstants as Constants
import NativeLiteralDoubleTypeReadback as Map
import NativeLiteralSProductFirstTable as First
import NativeLiteralSProductMetadata as Meta
import NativeLiteralDoubleApplyInstance as Apply
import NativeLiteralConstantDomain as CD
import NativeTyping as N
import NativePreservation as Pres
import NativeConfluence as Conf
import BoundedReduction as R

data BodyTag : Set where
  head : First.Prefix → BodyTag
  sort : Nat → BodyTag

module Indices (k a : Nat) where
  module I = First.Indices k a
  body : First.Prefix → BodyTag
  body First.s1 = head First.s4
  body First.s4 = sort I.r2
  body First.s5 = head (First.s11 I.r3)
  body First.s6 = head (First.s15 I.r4)
  body First.s7 = head (First.s20 I.r5)
  body (First.s11 q) = sort I.m32
  body (First.s12 q) = head (First.s11 zero)
  body (First.s15 q) = sort I.m42
  body (First.s16 q) = head (First.s11 I.m43)
  body (First.s17 q) = head (First.s15 zero)
  body (First.s20 q) = sort I.m52
  body (First.s21 q) = head (First.s11 I.m53)
  body (First.s22 q) = head (First.s15 I.m54)
  body (First.s23 q) = head (First.s20 zero)

module Body (a b c : Nat) where
  code : BodyTag → P.Code zero
  code (head p) = Start.Build.code a b c p
  code (sort q) = Sort.Build.code a b c q
  classifier : BodyTag → N.Term zero
  classifier (head p) = Start.Build.classifier a b c p
  classifier (sort q) = Sort.Build.classifier a b c q
  typed : (p : BodyTag) → N.Typ N.empty (P.expand (code p)) (classifier p)
  typed (head p) = Start.Build.typed a b c p
  typed (sort q) = Sort.Build.typed a b c q
  normal : BodyTag → N.Term zero
  normal (head p) = Start.Build.normal a b c p
  normal (sort q) = Sort.Build.normal a b c q
  forward : (p : BodyTag) → R.Steps (P.expand (code p)) (normal p)
  forward (head p) = Start.Build.forward a b c p
  forward (sort q) = Sort.Build.forward a b c q

module Data (a b c : Nat) (tag : First.Prefix) where
  k = max (suc a) (suc b)
  d = suc a
  rB = suc k
  rC = First.Indices.rank2 k a tag
  X Y : P.Code zero
  X = P.universe a
  Y = P.atom (At.I6 a b)
  source = Start.Build.source a b c First.s1
  G = Start.Build.G a b c First.s1
  hG = Start.Build.hG a b c First.s1
  source-forward = Start.Build.source-forward a b c First.s1
  module B where
    h = P.atom {n = zero} (At.I6 k d)
    hh = At.scheme-typed N.empty (At.I6 k d)
    code = Map.Build.code a b k rB h G source hh hG source-forward
    typed = Map.Build.typed a b k rB h G source hh hG source-forward
    normal = Map.Build.normal a b k rB h G source hh hG source-forward
    forward = Map.Build.forward a b k rB h G source hh hG source-forward
  module C where
    p = Indices.body k a tag
    code = Body.code a b c p
    typed = Body.typed a b c p
    normal = Body.normal a b c p
    forward = Body.forward a b c p
  module F where
    code = Start.Build.code a b c tag
    typed = Start.Build.typed a b c tag
    normal = Start.Build.normal a b c tag
    forward = Start.Build.forward a b c tag
  module G′ where
    code = Constants.Build.B.code a b c
    typed = Constants.Build.B.typed a b c
    normal = Constants.Build.B.normal a b c
    forward = Constants.Build.B.forward a b c
  module HC where
    rank = suc (suc k)
    h = P.atom {n = zero} (At.P3 k d rC)
    hh = At.scheme-typed N.empty (At.P3 k d rC)
    inner = Map.Build.code a b k rank h G source hh hG source-forward
    inner-typed = Map.Build.typed a b k rank h G source hh hG source-forward
    inner-normal = Map.Build.normal a b k rank h G source hh hG source-forward
    inner-forward = Map.Build.forward a b k rank h G source hh hG source-forward
    code = Meta.Fold.code a b rank inner
    typed = Meta.Fold.typed a b rank inner inner-typed
    normal = Meta.folded a b inner-normal
    forward = Meta.Fold.forward a b rank inner inner-forward
  module HF where
    rank = First.Indices.rank1 k a tag
    h = P.atom {n = zero} (First.Indices.type-head k a tag)
    hh = First.Table.head-sorted k a zero tag
    inner = Map.Build.code a b k rank h G source hh hG source-forward
    inner-typed = Map.Build.typed a b k rank h G source hh hG source-forward
    inner-normal = Map.Build.normal a b k rank h G source hh hG source-forward
    inner-forward = Map.Build.forward a b k rank h G source hh hG source-forward
    code = Meta.Fold.code a b rank inner
    typed = Meta.Fold.typed a b rank inner inner-typed
    normal = Meta.folded a b inner-normal
    forward = Meta.Fold.forward a b rank inner inner-forward
  module HG where
    code = Meta.Fold.code a b rB B.code
    typed = Meta.Fold.typed a b rB B.code B.typed
    normal = Meta.folded a b B.normal
    forward = Meta.Fold.forward a b rB B.code B.forward
  module T = Apply.Targets zero d rB rC (P.expand X) (P.expand Y) B.normal C.normal F.normal G′.normal
  hX = N.universe {Γ = N.empty} a
  hY = At.scheme-typed N.empty (At.I6 a b)
  hB : N.Typ N.empty B.normal T.B-type
  hB = N.conversion (Pres.subject-reductions N.wf-empty B.typed B.forward)
    (T.B-sorted hX hY) (CD.beta-rounds 16 refl)
  hg : N.Typ N.empty G′.normal T.g-type
  hg = N.conversion (Pres.subject-reductions N.wf-empty G′.typed G′.forward)
    (T.g-sorted hX hY hB) (CD.beta-rounds 32 refl)
  hc-related : N.Beta HC.normal T.hc
  hc-related = CD.beta-rounds 32 refl
  hg-related : N.Beta HG.normal T.hg
  hg-related = CD.beta-rounds 32 refl

module Proofs (a b c : Nat) where
  hf-related : (tag : First.Prefix) → let open Data a b c tag in N.Beta HF.normal T.hf
  hf-related First.s1 = let open Data a b c First.s1 in CD.beta-rounds 32 refl
  hf-related First.s4 = let open Data a b c First.s4 in CD.beta-rounds 32 refl
  hf-related First.s5 = let open Data a b c First.s5 in CD.beta-rounds 32 refl
  hf-related First.s6 = let open Data a b c First.s6 in CD.beta-rounds 32 refl
  hf-related First.s7 = let open Data a b c First.s7 in CD.beta-rounds 32 refl
  hf-related (First.s11 q) = let open Data a b c (First.s11 q) in CD.beta-rounds 32 refl
  hf-related (First.s12 q) = let open Data a b c (First.s12 q) in CD.beta-rounds 32 refl
  hf-related (First.s15 q) = let open Data a b c (First.s15 q) in CD.beta-rounds 32 refl
  hf-related (First.s16 q) = let open Data a b c (First.s16 q) in CD.beta-rounds 32 refl
  hf-related (First.s17 q) = let open Data a b c (First.s17 q) in CD.beta-rounds 32 refl
  hf-related (First.s20 q) = let open Data a b c (First.s20 q) in CD.beta-rounds 32 refl
  hf-related (First.s21 q) = let open Data a b c (First.s21 q) in CD.beta-rounds 32 refl
  hf-related (First.s22 q) = let open Data a b c (First.s22 q) in CD.beta-rounds 32 refl
  hf-related (First.s23 q) = let open Data a b c (First.s23 q) in CD.beta-rounds 32 refl

  hC : (tag : First.Prefix) → let open Data a b c tag in N.Typ N.empty C.normal T.C-type
  hC First.s1 = let open Data a b c First.s1 in N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
      (T.C-sorted hX hY hB) (CD.beta-rounds 32 refl)
  hC First.s4 = let open Data a b c First.s4 in N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
      (T.C-sorted hX hY hB) (CD.beta-rounds 32 refl)
  hC First.s5 = let open Data a b c First.s5 in N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
      (T.C-sorted hX hY hB) (CD.beta-rounds 32 refl)
  hC First.s6 = let open Data a b c First.s6 in N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
      (T.C-sorted hX hY hB) (CD.beta-rounds 32 refl)
  hC First.s7 = let open Data a b c First.s7 in N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
      (T.C-sorted hX hY hB) (CD.beta-rounds 32 refl)
  hC (First.s11 q) = let open Data a b c (First.s11 q) in N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
      (T.C-sorted hX hY hB) (CD.beta-rounds 32 refl)
  hC (First.s12 q) = let open Data a b c (First.s12 q) in N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
      (T.C-sorted hX hY hB) (CD.beta-rounds 32 refl)
  hC (First.s15 q) = let open Data a b c (First.s15 q) in N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
      (T.C-sorted hX hY hB) (CD.beta-rounds 32 refl)
  hC (First.s16 q) = let open Data a b c (First.s16 q) in N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
      (T.C-sorted hX hY hB) (CD.beta-rounds 32 refl)
  hC (First.s17 q) = let open Data a b c (First.s17 q) in N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
      (T.C-sorted hX hY hB) (CD.beta-rounds 32 refl)
  hC (First.s20 q) = let open Data a b c (First.s20 q) in N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
      (T.C-sorted hX hY hB) (CD.beta-rounds 32 refl)
  hC (First.s21 q) = let open Data a b c (First.s21 q) in N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
      (T.C-sorted hX hY hB) (CD.beta-rounds 32 refl)
  hC (First.s22 q) = let open Data a b c (First.s22 q) in N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
      (T.C-sorted hX hY hB) (CD.beta-rounds 32 refl)
  hC (First.s23 q) = let open Data a b c (First.s23 q) in N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
      (T.C-sorted hX hY hB) (CD.beta-rounds 32 refl)

  hf : (tag : First.Prefix) → let open Data a b c tag in N.Typ N.empty F.normal T.f-type
  hf First.s1 = let open Data a b c First.s1 in N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
      (T.f-sorted hX hY hB (hC First.s1)) (CD.beta-rounds 32 refl)
  hf First.s4 = let open Data a b c First.s4 in N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
      (T.f-sorted hX hY hB (hC First.s4)) (CD.beta-rounds 32 refl)
  hf First.s5 = let open Data a b c First.s5 in N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
      (T.f-sorted hX hY hB (hC First.s5)) (CD.beta-rounds 32 refl)
  hf First.s6 = let open Data a b c First.s6 in N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
      (T.f-sorted hX hY hB (hC First.s6)) (CD.beta-rounds 32 refl)
  hf First.s7 = let open Data a b c First.s7 in N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
      (T.f-sorted hX hY hB (hC First.s7)) (CD.beta-rounds 32 refl)
  hf (First.s11 q) = let open Data a b c (First.s11 q) in N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
      (T.f-sorted hX hY hB (hC (First.s11 q))) (CD.beta-rounds 32 refl)
  hf (First.s12 q) = let open Data a b c (First.s12 q) in N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
      (T.f-sorted hX hY hB (hC (First.s12 q))) (CD.beta-rounds 32 refl)
  hf (First.s15 q) = let open Data a b c (First.s15 q) in N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
      (T.f-sorted hX hY hB (hC (First.s15 q))) (CD.beta-rounds 32 refl)
  hf (First.s16 q) = let open Data a b c (First.s16 q) in N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
      (T.f-sorted hX hY hB (hC (First.s16 q))) (CD.beta-rounds 32 refl)
  hf (First.s17 q) = let open Data a b c (First.s17 q) in N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
      (T.f-sorted hX hY hB (hC (First.s17 q))) (CD.beta-rounds 32 refl)
  hf (First.s20 q) = let open Data a b c (First.s20 q) in N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
      (T.f-sorted hX hY hB (hC (First.s20 q))) (CD.beta-rounds 32 refl)
  hf (First.s21 q) = let open Data a b c (First.s21 q) in N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
      (T.f-sorted hX hY hB (hC (First.s21 q))) (CD.beta-rounds 32 refl)
  hf (First.s22 q) = let open Data a b c (First.s22 q) in N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
      (T.f-sorted hX hY hB (hC (First.s22 q))) (CD.beta-rounds 32 refl)
  hf (First.s23 q) = let open Data a b c (First.s23 q) in N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
      (T.f-sorted hX hY hB (hC (First.s23 q))) (CD.beta-rounds 32 refl)

module Build (a b c : Nat) (tag : First.Prefix) where
  open Data a b c tag
  hC = Proofs.hC a b c tag
  hf = Proofs.hf a b c tag
  native = T.native-inputs hX hY hB hC hf hg
  pX = Apply.forward-program X (_ , hX) R.done
  pY = Apply.forward-program Y (_ , hY) R.done
  pB = Apply.forward-program B.code (_ , B.typed) B.forward
  pC = Apply.forward-program C.code (_ , C.typed) C.forward
  pf = Apply.forward-program F.code (_ , F.typed) F.forward
  pg = Apply.forward-program G′.code (_ , G′.typed) G′.forward
  hc = Apply.converted-program HC.code (_ , HC.typed) (N.beta-trans (Conf.steps-beta HC.forward) hc-related)
  hf′ = Apply.converted-program HF.code (_ , HF.typed) (N.beta-trans (Conf.steps-beta HF.forward) (Proofs.hf-related a b c tag))
  hg′ = Apply.converted-program HG.code (_ , HG.typed) (N.beta-trans (Conf.steps-beta HG.forward) hg-related)
  code = Apply.Instance.code zero d rB rC (P.expand X) (P.expand Y) B.normal C.normal F.normal G′.normal native pX pY pB pC pf pg hc hf′ hg′
  classifier = T.classifier
  typed = Apply.Instance.typed zero d rB rC (P.expand X) (P.expand Y) B.normal C.normal F.normal G′.normal native pX pY pB pC pf pg hc hf′ hg′
  normal = T.normal
  forward = Apply.Instance.forward zero d rB rC (P.expand X) (P.expand Y) B.normal C.normal F.normal G′.normal native pX pY pB pC pf pg hc hf′ hg′
