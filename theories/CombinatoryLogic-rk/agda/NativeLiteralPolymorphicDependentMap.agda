{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralPolymorphicDependentMap where

open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueBasis as Basis
import CatalogueStages as St
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralProgramSubstitution as Action
import NativeLiteralConstantDomain as CD
import NativeLiteralArrow as Arrow
import NativeLiteralPolymorphicConstant as PC
import NativeLiteralDependentComposition as Dep
import NativeCombinators as NC
import NativeConfluence as Conf
import NativeLiteralVaryingFamily as VF
import NativeTyping as N
import NativeAlgebra as A
import NativeLeibniz as L
import NativeSubstitution as Sub
import BoundedReduction as R

module Recipe {n : Nat} (a b e : Nat) (F h : P.Code n) where
  rs = St.domain-ranks (Basis.S a zero e)
  rank2 = St.suffix-rank rs e (fsuc (fsuc fzero))
  rank3 = St.suffix-rank rs e (fsuc (fsuc (fsuc fzero)))
  rank4 = St.suffix-rank rs e (fsuc (fsuc (fsuc (fsuc fzero))))
  meta4-rank = St.suffix-rank (St.take-ranks rs (fsuc (fsuc (fsuc (fsuc fzero))))) zero (fsuc (fsuc fzero))
  meta3-rank = St.suffix-rank (St.take-ranks rs (fsuc (fsuc (fsuc (fsuc fzero))))) zero (fsuc (fsuc (fsuc fzero)))
  h-rank = max 1 e
  domain-rank = max (suc a) 1
  f-domain-rank = max (suc a) h-rank
  meta-rank = St.suffix-rank (St.take-ranks rs (fsuc (fsuc (fsuc fzero)))) zero (fsuc (fsuc fzero))
  domain : P.Code n
  domain = P.universe a
  Binner : P.Code n
  Binner = P.atom (At.I7 a b)
  module Cinner = PC.Instance {n = n} a 1 (P.atom (At.P5 b e)) F
  h-type = P.apply (P.apply (P.atom (At.P1 zero e)) (P.universe b)) F
  module Finner = PC.Instance {n = n} a h-rank h-type h
  Cdomain : P.Code n
  Cdomain = P.apply (Arrow.CodomainFirst.code a 1) (P.atom (At.P5 b e))
  Fdomain : P.Code n
  Fdomain = P.apply (Arrow.CodomainFirst.code a h-rank) h-type
  module First where
    s : P.Code n
    s = P.atom (At.S1 zero (suc a) rank2 zero)
    p1 = P.apply s domain
    p2 = P.apply p1 (P.atom (At.I6 a zero))
    p3 = P.apply p2 (P.atom (At.S4 a zero e zero))
    p4 = P.apply p3 (P.atom (At.S1 a zero e zero))
    code = P.apply p4 Binner
  module Metadata where
    s : P.Code n
    s = P.atom (At.S1 zero (suc a) meta-rank zero)
    p1 = P.apply s domain
    p2 = P.apply p1 (P.atom (At.I6 a zero))
    p3 = P.apply p2 (P.atom (At.S11 a zero e rank3))
    p4 = P.apply p3 (P.atom (At.S5 a zero e zero))
    code = P.apply p4 Binner
  module Second where
    s : P.Code n
    s = P.atom (At.S1 zero domain-rank rank3 zero)
    p1 = P.apply s domain
    p2 = P.apply p1 Cdomain
    p3 = P.apply p2 Metadata.code
    p4 = P.apply p3 First.code
    code = P.apply p4 Cinner.code
  module Metadata4 where
    s : P.Code n
    s = P.atom (At.S1 zero (suc a) meta4-rank zero)
    p1 = P.apply s domain
    p2 = P.apply p1 (P.atom (At.I6 a zero))
    p3 = P.apply p2 (P.atom (At.S15 a zero e rank4))
    p4 = P.apply p3 (P.atom (At.S6 a zero e zero))
    code = P.apply p4 Binner
  module Metadata3 where
    s : P.Code n
    s = P.atom (At.S1 zero (suc a) meta-rank zero)
    p1 = P.apply s domain
    p2 = P.apply p1 (P.atom (At.I6 a zero))
    p3 = P.apply p2 (P.atom (At.S11 a zero e meta3-rank))
    p4 = P.apply p3 (P.atom (At.S16 a zero e rank4))
    code = P.apply p4 Binner
  module LastClassifier where
    s : P.Code n
    s = P.atom (At.S1 zero domain-rank meta3-rank zero)
    p1 = P.apply s domain
    p2 = P.apply p1 Cdomain
    p3 = P.apply p2 Metadata3.code
    p4 = P.apply p3 Metadata4.code
    code = P.apply p4 Cinner.code
  module Final where
    s : P.Code n
    s = P.atom (At.S1 zero f-domain-rank rank4 zero)
    p1 = P.apply s domain
    p2 = P.apply p1 Fdomain
    p3 = P.apply p2 LastClassifier.code
    p4 = P.apply p3 Second.code
    code = P.apply p4 Finner.code
  code = Final.code

module Template (a b e : Nat) where
  Γ : N.Context 2
  Γ = N.extend (N.extend N.empty (R.pi (R.U b) (R.U e))) (Dep.family (R.U b) (R.var fzero))
  wf : N.WellFormed Γ
  wf = N.wf-extend (N.wf-extend N.wf-empty (N.product (N.universe b) (N.universe e)))
    (Dep.family-sorted (N.universe b) (N.lookup-var fzero))
  F h : P.Code 2
  F = P.free (fsuc fzero)
  h = P.free fzero
  hF : N.Typ Γ (P.expand F) (R.pi (R.U b) (R.U e))
  hF = N.lookup-var (fsuc fzero)
  hh : N.Typ Γ (P.expand h) (Dep.family (R.U b) (P.expand F))
  hh = N.lookup-var fzero
  module Q = Recipe a b e F h
  c-domain-typed = N.application (Arrow.CodomainFirst.typed a 1 Γ wf) (At.scheme-typed Γ (At.P5 b e))
  h-type-typed = N.application (N.application (At.scheme-typed Γ (At.P1 zero e)) (N.universe b)) hF
  f-domain-typed = N.application (Arrow.CodomainFirst.typed a Q.h-rank Γ wf) h-type-typed
  c-inner-typed = Q.Cinner.typed (At.scheme-typed Γ (At.P5 b e)) hF
  f-inner-typed = Q.Finner.typed h-type-typed (N.conversion hh h-type-typed (CD.beta-rounds 2 refl))
  first-typed : P.Typed Γ Q.First.code
  first-typed = h5
    where
    h0 : P.Typed Γ Q.First.s
    h0 = At.classifier (At.S1 zero (suc a) (Q.rank2) zero) , At.scheme-typed Γ (At.S1 zero (suc a) (Q.rank2) zero)
    h1 : P.Typed Γ Q.First.p1
    h1 = P.apply-forward {f = Q.First.s} {x = Q.domain} wf h0 (N.universe a)
      R.done N.beta-refl
    h2 : P.Typed Γ Q.First.p2
    h2 = P.apply-forward {f = Q.First.p1} {x = P.atom (At.I6 a zero)} wf h1 (At.scheme-typed Γ (At.I6 a zero))
      (R.rounds-sound 32 (P.expand Q.First.p1)) (CD.beta-rounds 32 refl)
    h3 : P.Typed Γ Q.First.p3
    h3 = P.apply-forward {f = Q.First.p2} {x = P.atom (At.S4 a zero e zero)} wf h2 (At.scheme-typed Γ (At.S4 a zero e zero))
      (R.rounds-sound 32 (P.expand Q.First.p2)) (CD.beta-rounds 32 refl)
    h4 : P.Typed Γ Q.First.p4
    h4 = P.apply-forward {f = Q.First.p3} {x = P.atom (At.S1 a zero e zero)} wf h3 (At.scheme-typed Γ (At.S1 a zero e zero))
      (R.rounds-sound 32 (P.expand Q.First.p3)) (CD.beta-rounds 32 refl)
    h5 : P.Typed Γ Q.First.code
    h5 = P.apply-forward {f = Q.First.p4} {x = Q.Binner} wf h4 (At.scheme-typed Γ (At.I7 a b))
      (R.rounds-sound 32 (P.expand Q.First.p4)) (CD.beta-rounds 32 refl)
  metadata-typed : P.Typed Γ Q.Metadata.code
  metadata-typed = h5
    where
    h0 : P.Typed Γ Q.Metadata.s
    h0 = At.classifier (At.S1 zero (suc a) (Q.meta-rank) zero) , At.scheme-typed Γ (At.S1 zero (suc a) (Q.meta-rank) zero)
    h1 : P.Typed Γ Q.Metadata.p1
    h1 = P.apply-forward {f = Q.Metadata.s} {x = Q.domain} wf h0 (N.universe a)
      R.done N.beta-refl
    h2 : P.Typed Γ Q.Metadata.p2
    h2 = P.apply-forward {f = Q.Metadata.p1} {x = P.atom (At.I6 a zero)} wf h1 (At.scheme-typed Γ (At.I6 a zero))
      (R.rounds-sound 32 (P.expand Q.Metadata.p1)) (CD.beta-rounds 32 refl)
    h3 : P.Typed Γ Q.Metadata.p3
    h3 = P.apply-forward {f = Q.Metadata.p2} {x = P.atom (At.S11 a zero e Q.rank3)} wf h2 (At.scheme-typed Γ (At.S11 a zero e Q.rank3))
      (R.rounds-sound 32 (P.expand Q.Metadata.p2)) (CD.beta-rounds 32 refl)
    h4 : P.Typed Γ Q.Metadata.p4
    h4 = P.apply-forward {f = Q.Metadata.p3} {x = P.atom (At.S5 a zero e zero)} wf h3 (At.scheme-typed Γ (At.S5 a zero e zero))
      (R.rounds-sound 32 (P.expand Q.Metadata.p3)) (CD.beta-rounds 32 refl)
    h5 : P.Typed Γ Q.Metadata.code
    h5 = P.apply-forward {f = Q.Metadata.p4} {x = Q.Binner} wf h4 (At.scheme-typed Γ (At.I7 a b))
      (R.rounds-sound 32 (P.expand Q.Metadata.p4)) (CD.beta-rounds 32 refl)
  second-typed : P.Typed Γ Q.Second.code
  second-typed = h5
    where
    h0 : P.Typed Γ Q.Second.s
    h0 = At.classifier (At.S1 zero (Q.domain-rank) (Q.rank3) zero) , At.scheme-typed Γ (At.S1 zero (Q.domain-rank) (Q.rank3) zero)
    h1 : P.Typed Γ Q.Second.p1
    h1 = P.apply-forward {f = Q.Second.s} {x = Q.domain} wf h0 (N.universe a)
      R.done N.beta-refl
    h2 : P.Typed Γ Q.Second.p2
    h2 = P.apply-forward {f = Q.Second.p1} {x = Q.Cdomain} wf h1 (c-domain-typed)
      (R.rounds-sound 32 (P.expand Q.Second.p1)) (CD.beta-rounds 32 refl)
    h3 : P.Typed Γ Q.Second.p3
    h3 = P.apply-forward {f = Q.Second.p2} {x = Q.Metadata.code} wf h2 (snd metadata-typed)
      (R.rounds-sound 32 (P.expand Q.Second.p2)) (CD.beta-rounds 32 refl)
    h4 : P.Typed Γ Q.Second.p4
    h4 = P.apply-forward {f = Q.Second.p3} {x = Q.First.code} wf h3 (snd first-typed)
      (R.rounds-sound 32 (P.expand Q.Second.p3)) (CD.beta-rounds 32 refl)
    h5 : P.Typed Γ Q.Second.code
    h5 = P.apply-forward {f = Q.Second.p4} {x = Q.Cinner.code} wf h4 (c-inner-typed)
      (R.rounds-sound 32 (P.expand Q.Second.p4)) (CD.beta-rounds 32 refl)
  metadata4-typed : P.Typed Γ Q.Metadata4.code
  metadata4-typed = h5
    where
    h0 : P.Typed Γ Q.Metadata4.s
    h0 = At.classifier (At.S1 zero (suc a) (Q.meta4-rank) zero) , At.scheme-typed Γ (At.S1 zero (suc a) (Q.meta4-rank) zero)
    h1 : P.Typed Γ Q.Metadata4.p1
    h1 = P.apply-forward {f = Q.Metadata4.s} {x = Q.domain} wf h0 (N.universe a)
      R.done N.beta-refl
    h2 : P.Typed Γ Q.Metadata4.p2
    h2 = P.apply-forward {f = Q.Metadata4.p1} {x = P.atom (At.I6 a zero)} wf h1 (At.scheme-typed Γ (At.I6 a zero))
      (R.rounds-sound 32 (P.expand Q.Metadata4.p1)) (CD.beta-rounds 32 refl)
    h3 : P.Typed Γ Q.Metadata4.p3
    h3 = P.apply-forward {f = Q.Metadata4.p2} {x = P.atom (At.S15 a zero e Q.rank4)} wf h2 (At.scheme-typed Γ (At.S15 a zero e Q.rank4))
      (R.rounds-sound 32 (P.expand Q.Metadata4.p2)) (CD.beta-rounds 32 refl)
    h4 : P.Typed Γ Q.Metadata4.p4
    h4 = P.apply-forward {f = Q.Metadata4.p3} {x = P.atom (At.S6 a zero e zero)} wf h3 (At.scheme-typed Γ (At.S6 a zero e zero))
      (R.rounds-sound 32 (P.expand Q.Metadata4.p3)) (CD.beta-rounds 32 refl)
    h5 : P.Typed Γ Q.Metadata4.code
    h5 = P.apply-forward {f = Q.Metadata4.p4} {x = Q.Binner} wf h4 (At.scheme-typed Γ (At.I7 a b))
      (R.rounds-sound 32 (P.expand Q.Metadata4.p4)) (CD.beta-rounds 32 refl)
  metadata3-typed : P.Typed Γ Q.Metadata3.code
  metadata3-typed = h5
    where
    h0 : P.Typed Γ Q.Metadata3.s
    h0 = At.classifier (At.S1 zero (suc a) (Q.meta-rank) zero) , At.scheme-typed Γ (At.S1 zero (suc a) (Q.meta-rank) zero)
    h1 : P.Typed Γ Q.Metadata3.p1
    h1 = P.apply-forward {f = Q.Metadata3.s} {x = Q.domain} wf h0 (N.universe a)
      R.done N.beta-refl
    h2 : P.Typed Γ Q.Metadata3.p2
    h2 = P.apply-forward {f = Q.Metadata3.p1} {x = P.atom (At.I6 a zero)} wf h1 (At.scheme-typed Γ (At.I6 a zero))
      (R.rounds-sound 32 (P.expand Q.Metadata3.p1)) (CD.beta-rounds 32 refl)
    h3 : P.Typed Γ Q.Metadata3.p3
    h3 = P.apply-forward {f = Q.Metadata3.p2} {x = P.atom (At.S11 a zero e Q.meta3-rank)} wf h2 (At.scheme-typed Γ (At.S11 a zero e Q.meta3-rank))
      (R.rounds-sound 32 (P.expand Q.Metadata3.p2)) (CD.beta-rounds 32 refl)
    h4 : P.Typed Γ Q.Metadata3.p4
    h4 = P.apply-forward {f = Q.Metadata3.p3} {x = P.atom (At.S16 a zero e Q.rank4)} wf h3 (At.scheme-typed Γ (At.S16 a zero e Q.rank4))
      (R.rounds-sound 32 (P.expand Q.Metadata3.p3)) (CD.beta-rounds 32 refl)
    h5 : P.Typed Γ Q.Metadata3.code
    h5 = P.apply-forward {f = Q.Metadata3.p4} {x = Q.Binner} wf h4 (At.scheme-typed Γ (At.I7 a b))
      (R.rounds-sound 32 (P.expand Q.Metadata3.p4)) (CD.beta-rounds 32 refl)
  last-classifier-typed : P.Typed Γ Q.LastClassifier.code
  last-classifier-typed = h5
    where
    h0 : P.Typed Γ Q.LastClassifier.s
    h0 = At.classifier (At.S1 zero (Q.domain-rank) (Q.meta3-rank) zero) , At.scheme-typed Γ (At.S1 zero (Q.domain-rank) (Q.meta3-rank) zero)
    h1 : P.Typed Γ Q.LastClassifier.p1
    h1 = P.apply-forward {f = Q.LastClassifier.s} {x = Q.domain} wf h0 (N.universe a)
      R.done N.beta-refl
    h2 : P.Typed Γ Q.LastClassifier.p2
    h2 = P.apply-forward {f = Q.LastClassifier.p1} {x = Q.Cdomain} wf h1 (c-domain-typed)
      (R.rounds-sound 32 (P.expand Q.LastClassifier.p1)) (CD.beta-rounds 32 refl)
    h3 : P.Typed Γ Q.LastClassifier.p3
    h3 = P.apply-forward {f = Q.LastClassifier.p2} {x = Q.Metadata3.code} wf h2 (snd metadata3-typed)
      (R.rounds-sound 32 (P.expand Q.LastClassifier.p2)) (CD.beta-rounds 32 refl)
    h4 : P.Typed Γ Q.LastClassifier.p4
    h4 = P.apply-forward {f = Q.LastClassifier.p3} {x = Q.Metadata4.code} wf h3 (snd metadata4-typed)
      (R.rounds-sound 32 (P.expand Q.LastClassifier.p3)) (CD.beta-rounds 32 refl)
    h5 : P.Typed Γ Q.LastClassifier.code
    h5 = P.apply-forward {f = Q.LastClassifier.p4} {x = Q.Cinner.code} wf h4 (c-inner-typed)
      (R.rounds-sound 32 (P.expand Q.LastClassifier.p4)) (CD.beta-rounds 32 refl)
  final-typed : P.Typed Γ Q.Final.code
  final-typed = h5
    where
    h0 : P.Typed Γ Q.Final.s
    h0 = At.classifier (At.S1 zero (Q.f-domain-rank) (Q.rank4) zero) , At.scheme-typed Γ (At.S1 zero (Q.f-domain-rank) (Q.rank4) zero)
    h1 : P.Typed Γ Q.Final.p1
    h1 = P.apply-forward {f = Q.Final.s} {x = Q.domain} wf h0 (N.universe a)
      R.done N.beta-refl
    h2 : P.Typed Γ Q.Final.p2
    h2 = P.apply-forward {f = Q.Final.p1} {x = Q.Fdomain} wf h1 (f-domain-typed)
      (R.rounds-sound 32 (P.expand Q.Final.p1)) (CD.beta-rounds 32 refl)
    h3 : P.Typed Γ Q.Final.p3
    h3 = P.apply-forward {f = Q.Final.p2} {x = Q.LastClassifier.code} wf h2 (snd last-classifier-typed)
      (R.rounds-sound 32 (P.expand Q.Final.p2)) (CD.beta-rounds 32 refl)
    h4 : P.Typed Γ Q.Final.p4
    h4 = P.apply-forward {f = Q.Final.p3} {x = Q.Second.code} wf h3 (snd second-typed)
      (R.rounds-sound 32 (P.expand Q.Final.p3)) (CD.beta-rounds 32 refl)
    h5 : P.Typed Γ Q.Final.code
    h5 = P.apply-forward {f = Q.Final.p4} {x = Q.Finner.code} wf h4 (f-inner-typed)
      (R.rounds-sound 32 (P.expand Q.Final.p4)) (CD.beta-rounds 32 refl)
  normal : N.Term 2
  normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
    (R.lam (R.var (fsuc fzero)) (R.app (R.var (fsuc (fsuc (fsuc fzero))))
      (R.app (R.var (fsuc fzero)) (R.var fzero)))))
  classifier : N.Term 2
  classifier = R.pi (R.U a) (R.pi (R.pi (R.var fzero) (R.U b))
    (R.pi (R.var (fsuc fzero)) (R.app (R.var (fsuc (fsuc (fsuc (fsuc fzero)))))
      (R.app (R.var (fsuc fzero)) (R.var fzero)))))
  normal-typed : N.Typ Γ normal classifier
  normal-typed = N.abstraction (N.universe a)
    (N.abstraction (N.product (N.lookup-var fzero) (N.universe b))
      (N.abstraction (N.lookup-var (fsuc fzero))
        (N.application (N.lookup-var (fsuc (fsuc (fsuc fzero))))
          (N.application (N.lookup-var (fsuc fzero)) (N.lookup-var fzero)))))
  forward : R.Steps (P.expand Q.code) normal
  forward = R.rounds-sound 32 (P.expand Q.code)
  precisely-typed : N.Typ Γ (P.expand Q.code) classifier
  precisely-typed = P.retype-forward {t = Q.code} wf final-typed normal-typed forward

module Instance {n : Nat} (a b e : Nat) (F h : P.Code n) where
  module T = Template a b e
  module Q = Recipe a b e F h
  code : P.Code n
  code = Q.code
  images : Fin 2 → P.Code n
  images i = R.caseFin i h (λ j → R.caseFin j F (λ ()))
  σ : Fin 2 → N.Term n
  σ i = P.expand (images i)
  classifier : N.Term n
  classifier = R.pi (R.U a) (R.pi (R.pi (R.var fzero) (R.U b))
    (R.pi (R.var (fsuc fzero)) (R.app (R.shift (R.shift (R.shift (P.expand F))))
      (R.app (R.var (fsuc fzero)) (R.var fzero)))))
  typed : {Γ : N.Context n} → N.Typ Γ (P.expand F) (R.pi (R.U b) (R.U e))
    → N.Typ Γ (P.expand h) (Dep.family (R.U b) (P.expand F))
    → N.Typ Γ (P.expand code) classifier
  typed {Γ} hF hh = Action.typed images valid {t = T.Q.code} T.precisely-typed
    where
    valid : Sub.TypedSub T.Γ Γ σ
    valid i = A.fin-cases (λ i → N.Typ Γ (σ i) (R.replace σ (N.lookup T.Γ i))) i
      (subst (N.Typ Γ (P.expand h)) (sym (Dep.family-replace σ (R.U b) (P.expand T.F))) hh)
      (λ j → A.fin-cases (λ j → N.Typ Γ (σ (fsuc j)) (R.replace σ (N.lookup T.Γ (fsuc j)))) j hF (λ ()))
  normal : N.Term n
  normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
    (R.lam (R.var (fsuc fzero)) (R.app (R.shift (R.shift (R.shift (P.expand h))))
      (R.app (R.var (fsuc fzero)) (R.var fzero)))))
  forward : R.Steps (P.expand code) normal
  forward = subst2 R.Steps (Action.expand-replace images T.Q.code) refl (Action.steps σ T.forward)
