{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSProductSecondTable where

open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralSProductFirstTable as First
import NativeLiteralSProductDomain as Domain
import NativeLiteralSProductMetadata as Meta
import NativeLiteralSDependentMetadata as Cmeta
import NativeLiteralDoubleApply as Double
import NativeLiteralDoubleApplyInstance as Instance
import NativeLiteralConstantDomain as CD
import NativeSubstitutionExtension as Env
import NativeTyping as N
import NativePreservation as Pres
import NativeConfluence as Conf
import BoundedReduction as R

data Prefix : Set where
  s1 s5 s6 s7 : Prefix
  s16 s21 s22 : Nat → Prefix

module Indices (a b : Nat) where
  head : Prefix → First.Prefix
  head s1 = First.s1
  head s5 = First.s5
  head s6 = First.s6
  head s7 = First.s7
  head (s16 q) = First.s16 q
  head (s21 q) = First.s21 q
  head (s22 q) = First.s22 q
  body : Prefix → First.Prefix
  body s1 = First.s5
  body s5 = First.s12 (First.Indices.r3 a b)
  body s6 = First.s16 (First.Indices.r4 a b)
  body s7 = First.s21 (First.Indices.r5 a b)
  body (s16 q) = First.s12 (First.Indices.m43 a b)
  body (s21 q) = First.s12 (First.Indices.m53 a b)
  body (s22 q) = First.s16 (First.Indices.m54 a b)
  meta : Prefix → Meta.Tag
  meta s1 = Meta.main
  meta s5 = Meta.c-sort (First.Indices.r3 a b)
  meta s6 = Meta.f-sort (First.Indices.r4 a b)
  meta s7 = Meta.g-sort (First.Indices.r5 a b)
  meta (s16 q) = Meta.c-sort (First.Indices.m43 a b)
  meta (s21 q) = Meta.c-sort (First.Indices.m53 a b)
  meta (s22 q) = Meta.f-sort (First.Indices.m54 a b)
  rank : Prefix → Nat
  rank s1 = First.Indices.r3 a b
  rank s5 = zero
  rank s6 = First.Indices.m43 a b
  rank s7 = First.Indices.m53 a b
  rank (s16 q) = zero
  rank (s21 q) = zero
  rank (s22 q) = First.Indices.m43 a b

module Data (a b c : Nat) (tag : Prefix) where
  d = suc a
  rB = max (suc a) (suc (suc b))
  rC = Indices.rank a b tag
  r = max (suc b) c
  X Y : P.Code zero
  X = P.universe a
  Y = P.atom (At.I6 a b)
  module B where
    code = Domain.Build.code a b c
    normal = Domain.Build.normal a b c
    typed = Domain.Build.typed a b c
    forward = Domain.Build.forward a b c
  module C where
    code = First.Build.code a b c (Indices.body a b tag)
    normal = First.Build.normal a b c (Indices.body a b tag)
    typed = First.Build.typed a b c (Indices.body a b tag)
    forward = First.Build.forward a b c (Indices.body a b tag)
  module F where
    code = First.Build.code a b c (Indices.head a b tag)
    normal = First.Build.normal a b c (Indices.head a b tag)
    typed = First.Build.typed a b c (Indices.head a b tag)
    forward = First.Build.forward a b c (Indices.head a b tag)
  module G where
    code = Cmeta.Build.code {n = zero} a b c r
    normal = Cmeta.Build.normal {n = zero} a b c r
    typed = Cmeta.Build.typed a b c r N.empty N.wf-empty
    forward = Cmeta.Build.forward {n = zero} a b c r
  module HC where
    code = Meta.Build.code a b c (Meta.c-sort rC)
    normal = Meta.Build.normal a b c (Meta.c-sort rC)
    typed = Meta.Build.typed a b c (Meta.c-sort rC)
    forward = Meta.Build.forward a b c (Meta.c-sort rC)
  module HF where
    code = Meta.Build.code a b c (Indices.meta a b tag)
    normal = Meta.Build.normal a b c (Indices.meta a b tag)
    typed = Meta.Build.typed a b c (Indices.meta a b tag)
    forward = Meta.Build.forward a b c (Indices.meta a b tag)
  module HG where
    code = Meta.Fold.code a b rB B.code
    normal = Meta.folded a b B.normal
    typed = Meta.Fold.typed a b rB B.code B.typed
    forward = Meta.Fold.forward a b rB B.code B.forward
  σ0 : Fin zero → N.Term zero
  σ0 ()
  σ = Env.cons (Env.cons (Env.cons (Env.cons (Env.cons (Env.cons σ0 (P.expand X)) (P.expand Y)) B.normal) C.normal) F.normal) G.normal
  hc-related : N.Beta HC.normal (R.replace σ (Double.Template.ρ zero d rB rC (fsuc (fsuc fzero))))
  hc-related = CD.beta-rounds 32 refl
  hg-related : N.Beta HG.normal (R.replace σ (Double.Template.ρ zero d rB rC fzero))
  hg-related = CD.beta-rounds 32 refl

module Proofs (a b c : Nat) where
  hf-related : (tag : Prefix) → let open Data a b c tag in N.Beta HF.normal (R.replace σ (Double.Template.ρ zero d rB rC (fsuc fzero)))
  hf-related s1 = let open Data a b c s1 in CD.beta-rounds 32 refl
  hf-related s5 = let open Data a b c s5 in CD.beta-rounds 32 refl
  hf-related s6 = let open Data a b c s6 in CD.beta-rounds 32 refl
  hf-related s7 = let open Data a b c s7 in CD.beta-rounds 32 refl
  hf-related (s16 q) = let open Data a b c (s16 q) in CD.beta-rounds 32 refl
  hf-related (s21 q) = let open Data a b c (s21 q) in CD.beta-rounds 32 refl
  hf-related (s22 q) = let open Data a b c (s22 q) in CD.beta-rounds 32 refl

module Base (a b c : Nat) (tag : Prefix) where
  open Data a b c tag public
  module T = Instance.Targets zero d rB rC (P.expand X) (P.expand Y) B.normal C.normal F.normal G.normal
  hX = N.universe {Γ = N.empty} a
  hY = At.scheme-typed N.empty (At.I6 a b)
  hB : N.Typ N.empty B.normal T.B-type
  hB = N.conversion (Pres.subject-reductions N.wf-empty B.typed B.forward)
    (T.B-sorted hX hY) (CD.beta-rounds 16 refl)
  hg : N.Typ N.empty G.normal T.g-type
  hg = N.conversion (Pres.subject-reductions N.wf-empty G.typed G.forward)
    (T.g-sorted hX hY hB) (CD.beta-rounds 32 refl)

module Typing (a b c : Nat) where
  hC : (tag : Prefix) → let open Base a b c tag in N.Typ N.empty C.normal T.C-type
  hC s1 = let open Base a b c s1 in N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
      (T.C-sorted hX hY hB) (CD.beta-rounds 32 refl)
  hC s5 = let open Base a b c s5 in N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
      (T.C-sorted hX hY hB) (CD.beta-rounds 32 refl)
  hC s6 = let open Base a b c s6 in N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
      (T.C-sorted hX hY hB) (CD.beta-rounds 32 refl)
  hC s7 = let open Base a b c s7 in N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
      (T.C-sorted hX hY hB) (CD.beta-rounds 32 refl)
  hC (s16 q) = let open Base a b c (s16 q) in N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
      (T.C-sorted hX hY hB) (CD.beta-rounds 32 refl)
  hC (s21 q) = let open Base a b c (s21 q) in N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
      (T.C-sorted hX hY hB) (CD.beta-rounds 32 refl)
  hC (s22 q) = let open Base a b c (s22 q) in N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
      (T.C-sorted hX hY hB) (CD.beta-rounds 32 refl)
  hf : (tag : Prefix) → let open Base a b c tag in N.Typ N.empty F.normal T.f-type
  hf s1 = let open Base a b c s1 in N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
      (T.f-sorted hX hY hB (hC s1)) (CD.beta-rounds 32 refl)
  hf s5 = let open Base a b c s5 in N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
      (T.f-sorted hX hY hB (hC s5)) (CD.beta-rounds 32 refl)
  hf s6 = let open Base a b c s6 in N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
      (T.f-sorted hX hY hB (hC s6)) (CD.beta-rounds 32 refl)
  hf s7 = let open Base a b c s7 in N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
      (T.f-sorted hX hY hB (hC s7)) (CD.beta-rounds 32 refl)
  hf (s16 q) = let open Base a b c (s16 q) in N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
      (T.f-sorted hX hY hB (hC (s16 q))) (CD.beta-rounds 32 refl)
  hf (s21 q) = let open Base a b c (s21 q) in N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
      (T.f-sorted hX hY hB (hC (s21 q))) (CD.beta-rounds 32 refl)
  hf (s22 q) = let open Base a b c (s22 q) in N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
      (T.f-sorted hX hY hB (hC (s22 q))) (CD.beta-rounds 32 refl)

module Output (a b c : Nat) (tag : Prefix) where
  open Base a b c tag
  hC = Typing.hC a b c tag
  hf = Typing.hf a b c tag
  native = T.native-inputs hX hY hB hC hf hg
  pX = Instance.forward-program X (_ , hX) R.done
  pY = Instance.forward-program Y (_ , hY) R.done
  pB = Instance.forward-program B.code (_ , B.typed) B.forward
  pC = Instance.forward-program C.code (_ , C.typed) C.forward
  pf = Instance.forward-program F.code (_ , F.typed) F.forward
  pg = Instance.forward-program G.code (_ , G.typed) G.forward
  hc = Instance.converted-program HC.code (_ , HC.typed) (N.beta-trans (Conf.steps-beta HC.forward) hc-related)
  hf′ = Instance.converted-program HF.code (_ , HF.typed) (N.beta-trans (Conf.steps-beta HF.forward) (Proofs.hf-related a b c tag))
  hg′ = Instance.converted-program HG.code (_ , HG.typed) (N.beta-trans (Conf.steps-beta HG.forward) hg-related)
  module Result where
    code = Instance.Instance.code zero d rB rC (P.expand X) (P.expand Y) B.normal C.normal F.normal G.normal native pX pY pB pC pf pg hc hf′ hg′
    typed = Instance.Instance.typed zero d rB rC (P.expand X) (P.expand Y) B.normal C.normal F.normal G.normal native pX pY pB pC pf pg hc hf′ hg′
    forward = Instance.Instance.forward zero d rB rC (P.expand X) (P.expand Y) B.normal C.normal F.normal G.normal native pX pY pB pC pf pg hc hf′ hg′
  code = Result.code
  typed = Result.typed
  normal : N.Term zero
  normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
    (R.app (R.app (R.app (At.subject (First.Indices.head a b (Indices.head a b tag))) (R.var (fsuc fzero)))
      (R.lam (R.var (fsuc fzero)) (R.pi (R.app (R.var (fsuc fzero)) (R.var fzero)) (R.U c))))
      (R.lam (R.var (fsuc fzero)) (R.lam (R.pi (R.app (R.var (fsuc fzero)) (R.var fzero)) (R.U c)) (R.U r)))))

module Final (a b c : Nat) where
  forward : (tag : Prefix) → let open Output a b c tag in R.Steps (P.expand code) normal
  forward s1 = let open Output a b c s1 in R.steps-trans Result.forward
    (R.steps-lam R.done (R.steps-lam (R.next R.beta R.done)
      (R.steps-app (R.next (R.app-left R.beta) (R.next R.beta R.done))
        (R.next (R.app-left R.beta) (R.next R.beta R.done)))))

  forward s5 = let open Output a b c s5 in R.steps-trans Result.forward
    (R.steps-lam R.done (R.steps-lam (R.next R.beta R.done)
      (R.steps-app (R.next (R.app-left R.beta) (R.next R.beta R.done))
        (R.next (R.app-left R.beta) (R.next R.beta R.done)))))

  forward s6 = let open Output a b c s6 in R.steps-trans Result.forward
    (R.steps-lam R.done (R.steps-lam (R.next R.beta R.done)
      (R.steps-app (R.next (R.app-left R.beta) (R.next R.beta R.done))
        (R.next (R.app-left R.beta) (R.next R.beta R.done)))))

  forward s7 = let open Output a b c s7 in R.steps-trans Result.forward
    (R.steps-lam R.done (R.steps-lam (R.next R.beta R.done)
      (R.steps-app (R.next (R.app-left R.beta) (R.next R.beta R.done))
        (R.next (R.app-left R.beta) (R.next R.beta R.done)))))

  forward (s16 q) = let open Output a b c (s16 q) in R.steps-trans Result.forward
    (R.steps-lam R.done (R.steps-lam (R.next R.beta R.done)
      (R.steps-app (R.next (R.app-left R.beta) (R.next R.beta R.done))
        (R.next (R.app-left R.beta) (R.next R.beta R.done)))))

  forward (s21 q) = let open Output a b c (s21 q) in R.steps-trans Result.forward
    (R.steps-lam R.done (R.steps-lam (R.next R.beta R.done)
      (R.steps-app (R.next (R.app-left R.beta) (R.next R.beta R.done))
        (R.next (R.app-left R.beta) (R.next R.beta R.done)))))

  forward (s22 q) = let open Output a b c (s22 q) in R.steps-trans Result.forward
    (R.steps-lam R.done (R.steps-lam (R.next R.beta R.done)
      (R.steps-app (R.next (R.app-left R.beta) (R.next R.beta R.done))
        (R.next (R.app-left R.beta) (R.next R.beta R.done)))))


module Build (a b c : Nat) (tag : Prefix) where
  open Output a b c tag public
  forward = Final.forward a b c tag
