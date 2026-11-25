{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSProductOperator where

open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralSProductFirstTable as First
import NativeLiteralSProductSecondTable as Second
import NativeLiteralSProductFunction as Function
import NativeLiteralSProductDomain as Domain
import NativeLiteralSProductMetadata as Meta
import NativeLiteralDoubleApply as Double
import NativeLiteralDoubleApplyInstance as Instance
import NativeLiteralConstantDomain as CD
import NativeSubstitutionExtension as Env
import NativeTyping as N
import NativePreservation as Pres
import NativeConfluence as Conf
import BoundedReduction as R

module Data (a b c : Nat) where
  d = suc a
  rB = max (suc a) (suc (suc b))
  rC = First.Indices.r4 a b
  r = max (suc b) c
  X Y : P.Code zero
  X = P.universe a
  Y = P.atom (At.I6 a b)
  module B where
    code = Domain.AtSort.code a b c r
    normal = Domain.AtSort.normal a b c r
    typed = Domain.AtSort.typed a b c r
    forward = Domain.AtSort.forward a b c r
  module C where
    code = Second.Build.code a b c Second.s6
    normal = Second.Build.normal a b c Second.s6
    typed = Second.Build.typed a b c Second.s6
    forward = Second.Build.forward a b c Second.s6
  module F where
    code = Second.Build.code a b c Second.s1
    normal = Second.Build.normal a b c Second.s1
    typed = Second.Build.typed a b c Second.s1
    forward = Second.Build.forward a b c Second.s1
  module G where
    code = Function.Build.code a b c
    normal = Function.Build.normal a b c
    typed = Function.Build.typed a b c
    forward = Function.Build.forward a b c
  module HC where
    e = First.Indices.m43 a b
    t = Second.Build.code a b c (Second.s16 rC)
    h = N.conversion (Second.Build.typed a b c (Second.s16 rC))
      (Meta.sort₂-typed a b e) (CD.beta-rounds 32 refl)
    code = Meta.Fold.code a b e t
    normal = Meta.folded a b (Second.Build.normal a b c (Second.s16 rC))
    typed = Meta.Fold.typed a b e t h
    forward = Meta.Fold.forward a b e t (Second.Build.forward a b c (Second.s16 rC))
  module HF where
    e = First.Indices.r3 a b
    t = Second.Build.code a b c Second.s5
    h = N.conversion (Second.Build.typed a b c Second.s5)
      (Meta.sort₂-typed a b e) (CD.beta-rounds 32 refl)
    code = Meta.Fold.code a b e t
    normal = Meta.folded a b (Second.Build.normal a b c Second.s5)
    typed = Meta.Fold.typed a b e t h
    forward = Meta.Fold.forward a b e t (Second.Build.forward a b c Second.s5)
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
  hf-related : N.Beta HF.normal (R.replace σ (Double.Template.ρ zero d rB rC (fsuc fzero)))
  hf-related = CD.beta-rounds 32 refl
  hg-related : N.Beta HG.normal (R.replace σ (Double.Template.ρ zero d rB rC fzero))
  hg-related = CD.beta-rounds 32 refl

module Build (a b c : Nat) where
  open Data a b c
  module T = Instance.Targets zero d rB rC (P.expand X) (P.expand Y) B.normal C.normal F.normal G.normal
  hX = N.universe {Γ = N.empty} a
  hY = At.scheme-typed N.empty (At.I6 a b)
  hB : N.Typ N.empty B.normal T.B-type
  hB = N.conversion (Pres.subject-reductions N.wf-empty B.typed B.forward)
    (T.B-sorted hX hY) (CD.beta-rounds 16 refl)
  hC : N.Typ N.empty C.normal T.C-type
  hC = N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
    (T.C-sorted hX hY hB) (CD.beta-rounds 32 refl)
  hf : N.Typ N.empty F.normal T.f-type
  hf = N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
    (T.f-sorted hX hY hB hC) (CD.beta-rounds 32 refl)
  hg : N.Typ N.empty G.normal T.g-type
  hg = N.conversion (Pres.subject-reductions N.wf-empty G.typed G.forward)
    (T.g-sorted hX hY hB) (CD.beta-rounds 32 refl)
  native = T.native-inputs hX hY hB hC hf hg
  pX = Instance.forward-program X (_ , hX) R.done
  pY = Instance.forward-program Y (_ , hY) R.done
  pB = Instance.forward-program B.code (_ , B.typed) B.forward
  pC = Instance.forward-program C.code (_ , C.typed) C.forward
  pf = Instance.forward-program F.code (_ , F.typed) F.forward
  pg = Instance.forward-program G.code (_ , G.typed) G.forward
  hc = Instance.converted-program HC.code (_ , HC.typed) (N.beta-trans (Conf.steps-beta HC.forward) hc-related)
  hf′ = Instance.converted-program HF.code (_ , HF.typed) (N.beta-trans (Conf.steps-beta HF.forward) hf-related)
  hg′ = Instance.converted-program HG.code (_ , HG.typed) (N.beta-trans (Conf.steps-beta HG.forward) hg-related)
  module Result where
    code = Instance.Instance.code zero d rB rC (P.expand X) (P.expand Y) B.normal C.normal F.normal G.normal native pX pY pB pC pf pg hc hf′ hg′
    typed = Instance.Instance.typed zero d rB rC (P.expand X) (P.expand Y) B.normal C.normal F.normal G.normal native pX pY pB pC pf pg hc hf′ hg′
    forward = Instance.Instance.forward zero d rB rC (P.expand X) (P.expand Y) B.normal C.normal F.normal G.normal native pX pY pB pC pf pg hc hf′ hg′
  code = Result.code
  normal : N.Term zero
  normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
    (R.lam (R.pi (R.var (fsuc fzero)) (R.pi (R.app (R.var (fsuc fzero)) (R.var fzero)) (R.U c)))
      (R.lam (R.var (fsuc (fsuc fzero)))
        (R.pi (R.app (R.var (fsuc (fsuc fzero))) (R.var fzero))
          (R.app (R.app (R.var (fsuc (fsuc fzero))) (R.var (fsuc fzero))) (R.var fzero))))))
  classifier : N.Term zero
  classifier = R.pi (R.U a) (R.pi (R.pi (R.var fzero) (R.U b))
    (R.pi (R.pi (R.var (fsuc fzero)) (R.pi (R.app (R.var (fsuc fzero)) (R.var fzero)) (R.U c)))
      (R.pi (R.var (fsuc (fsuc fzero))) (R.U r))))
  normal-typed : N.Typ N.empty normal classifier
  normal-typed = N.abstraction (N.universe a)
    (N.abstraction (N.product (N.lookup-var fzero) (N.universe b))
      (N.abstraction (N.product (N.lookup-var (fsuc fzero))
        (N.product (N.application (N.lookup-var (fsuc fzero)) (N.lookup-var fzero)) (N.universe c)))
        (N.abstraction (N.lookup-var (fsuc (fsuc fzero)))
          (N.product (N.application (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var fzero))
            (N.application (N.application (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var (fsuc fzero))) (N.lookup-var fzero))))))
  forward : R.Steps (P.expand code) normal
  forward = R.steps-trans Result.forward (R.rounds-sound 16 T.normal)
  typed : N.Typ N.empty (P.expand code) classifier
  typed = P.retype-forward {t = code} N.wf-empty (_ , Result.typed) normal-typed forward
