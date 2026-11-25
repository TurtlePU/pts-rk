{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralPolymorphicMap where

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
import NativeLiteralSClassifierFamilies as Map
import NativeLiteralVaryingFamily as VF
import NativeTyping as N
import NativeAlgebra as A
import NativeLeibniz as L
import NativeSubstitution as Sub
import BoundedReduction as R

module Recipe {n : Nat} (a b : Nat) (h : P.Code n) where
  rs = St.domain-ranks (Basis.S a zero zero)
  rank2 = St.suffix-rank rs zero (fsuc (fsuc fzero))
  rank3 = St.suffix-rank rs zero (fsuc (fsuc (fsuc fzero)))
  domain-rank = max (suc a) 1
  meta-rank = St.suffix-rank (St.take-ranks rs (fsuc (fsuc (fsuc fzero)))) zero (fsuc (fsuc fzero))
  domain : P.Code n
  domain = P.universe a
  Binner : P.Code n
  Binner = P.atom (At.I7 a b)
  module Cinner = PC.Instance {n = n} a 1 (P.atom (At.P5 b zero)) (P.atom (At.P4 b (suc b)))
  module Finner = PC.Instance {n = n} a 1 (P.atom (At.P5 b (suc b))) h
  Cdomain : P.Code n
  Cdomain = P.apply (Arrow.CodomainFirst.code a 1) (P.atom (At.P5 b zero))
  Fdomain : P.Code n
  Fdomain = P.apply (Arrow.CodomainFirst.code a 1) (P.atom (At.P5 b (suc b)))
  module LastClassifier = VF.Instance zero domain-rank (Map.MapType.rank a b)
    domain Fdomain (Map.MapType.code a b)
  module First where
    s : P.Code n
    s = P.atom (At.S1 zero (suc a) rank2 zero)
    p1 = P.apply s domain
    p2 = P.apply p1 (P.atom (At.I6 a zero))
    p3 = P.apply p2 (P.atom (At.S4 a zero zero zero))
    p4 = P.apply p3 (P.atom (At.S1 a zero zero zero))
    code = P.apply p4 Binner
  module Metadata where
    s : P.Code n
    s = P.atom (At.S1 zero (suc a) meta-rank zero)
    p1 = P.apply s domain
    p2 = P.apply p1 (P.atom (At.I6 a zero))
    p3 = P.apply p2 (P.atom (At.S11 a zero zero rank3))
    p4 = P.apply p3 (P.atom (At.S5 a zero zero zero))
    code = P.apply p4 Binner
  module Second where
    s : P.Code n
    s = P.atom (At.S1 zero domain-rank rank3 zero)
    p1 = P.apply s domain
    p2 = P.apply p1 Cdomain
    p3 = P.apply p2 Metadata.code
    p4 = P.apply p3 First.code
    code = P.apply p4 Cinner.code
  module Final where
    s : P.Code n
    s = P.atom (At.S1 zero domain-rank (Map.MapType.rank a b) zero)
    p1 = P.apply s domain
    p2 = P.apply p1 Fdomain
    p3 = P.apply p2 LastClassifier.code
    p4 = P.apply p3 Second.code
    code = P.apply p4 Finner.code
  code = Final.code

module Template (a b : Nat) where
  Γ : N.Context 1
  Γ = N.extend N.empty (R.pi (R.U b) (R.U (suc b)))
  wf : N.WellFormed Γ
  wf = N.wf-extend N.wf-empty (N.product (N.universe b) (N.universe (suc b)))
  h : P.Code 1
  h = P.free fzero
  hh : N.Typ Γ (P.expand h) (R.pi (R.U b) (R.U (suc b)))
  hh = N.lookup-var fzero
  module Q = Recipe a b h
  c-domain-typed = N.application (Arrow.CodomainFirst.typed a 1 Γ wf) (At.scheme-typed Γ (At.P5 b zero))
  f-domain-typed = N.application (Arrow.CodomainFirst.typed a 1 Γ wf) (At.scheme-typed Γ (At.P5 b (suc b)))
  c-inner-typed = Q.Cinner.typed (At.scheme-typed Γ (At.P5 b zero)) (At.scheme-typed Γ (At.P4 b (suc b)))
  f-inner-typed = Q.Finner.typed (At.scheme-typed Γ (At.P5 b (suc b))) hh
  last-classifier-typed = Q.LastClassifier.typed (N.universe a) f-domain-typed (Map.MapType.typed a b Γ wf)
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
    h3 = P.apply-forward {f = Q.First.p2} {x = P.atom (At.S4 a zero zero zero)} wf h2 (At.scheme-typed Γ (At.S4 a zero zero zero))
      (R.rounds-sound 32 (P.expand Q.First.p2)) (CD.beta-rounds 32 refl)
    h4 : P.Typed Γ Q.First.p4
    h4 = P.apply-forward {f = Q.First.p3} {x = P.atom (At.S1 a zero zero zero)} wf h3 (At.scheme-typed Γ (At.S1 a zero zero zero))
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
    h3 = P.apply-forward {f = Q.Metadata.p2} {x = P.atom (At.S11 a zero zero Q.rank3)} wf h2 (At.scheme-typed Γ (At.S11 a zero zero Q.rank3))
      (R.rounds-sound 32 (P.expand Q.Metadata.p2)) (CD.beta-rounds 32 refl)
    h4 : P.Typed Γ Q.Metadata.p4
    h4 = P.apply-forward {f = Q.Metadata.p3} {x = P.atom (At.S5 a zero zero zero)} wf h3 (At.scheme-typed Γ (At.S5 a zero zero zero))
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
  final-typed : P.Typed Γ Q.Final.code
  final-typed = h5
    where
    h0 : P.Typed Γ Q.Final.s
    h0 = At.classifier (At.S1 zero (Q.domain-rank) (Map.MapType.rank a b) zero) , At.scheme-typed Γ (At.S1 zero (Q.domain-rank) (Map.MapType.rank a b) zero)
    h1 : P.Typed Γ Q.Final.p1
    h1 = P.apply-forward {f = Q.Final.s} {x = Q.domain} wf h0 (N.universe a)
      R.done N.beta-refl
    h2 : P.Typed Γ Q.Final.p2
    h2 = P.apply-forward {f = Q.Final.p1} {x = Q.Fdomain} wf h1 (f-domain-typed)
      (R.rounds-sound 32 (P.expand Q.Final.p1)) (CD.beta-rounds 32 refl)
    h3 : P.Typed Γ Q.Final.p3
    h3 = P.apply-forward {f = Q.Final.p2} {x = Q.LastClassifier.code} wf h2 (last-classifier-typed)
      (R.rounds-sound 32 (P.expand Q.Final.p2)) (CD.beta-rounds 32 refl)
    h4 : P.Typed Γ Q.Final.p4
    h4 = P.apply-forward {f = Q.Final.p3} {x = Q.Second.code} wf h3 (snd second-typed)
      (R.rounds-sound 32 (P.expand Q.Final.p3)) (CD.beta-rounds 32 refl)
    h5 : P.Typed Γ Q.Final.code
    h5 = P.apply-forward {f = Q.Final.p4} {x = Q.Finner.code} wf h4 (f-inner-typed)
      (R.rounds-sound 32 (P.expand Q.Final.p4)) (CD.beta-rounds 32 refl)
  normal : N.Term 1
  normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
    (R.lam (R.var (fsuc fzero)) (R.app (R.var (fsuc (fsuc (fsuc fzero))))
      (R.app (R.var (fsuc fzero)) (R.var fzero)))))
  classifier : N.Term 1
  classifier = R.pi (R.U a) (R.pi (R.pi (R.var fzero) (R.U b))
    (R.pi (R.var (fsuc fzero)) (R.U (suc b))))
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

module Instance {n : Nat} (a b : Nat) (h : P.Code n) where
  module T = Template a b
  module Q = Recipe a b h
  code : P.Code n
  code = Q.code
  images : Fin 1 → P.Code n
  images i = R.caseFin i h (λ ())
  σ : Fin 1 → N.Term n
  σ i = P.expand (images i)
  classifier : N.Term n
  classifier = R.pi (R.U a) (R.pi (R.pi (R.var fzero) (R.U b))
    (R.pi (R.var (fsuc fzero)) (R.U (suc b))))
  typed : {Γ : N.Context n} → N.Typ Γ (P.expand h) (R.pi (R.U b) (R.U (suc b)))
    → N.Typ Γ (P.expand code) classifier
  typed {Γ} hh = Action.typed images valid {t = T.Q.code} T.precisely-typed
    where
    valid : Sub.TypedSub T.Γ Γ σ
    valid i = A.fin-cases (λ i → N.Typ Γ (σ i) (R.replace σ (N.lookup T.Γ i))) i hh (λ ())
  normal : N.Term n
  normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
    (R.lam (R.var (fsuc fzero)) (R.app (R.shift (R.shift (R.shift (P.expand h))))
      (R.app (R.var (fsuc fzero)) (R.var fzero)))))
  forward : R.Steps (P.expand code) normal
  forward = subst2 R.Steps (Action.expand-replace images T.Q.code) refl (Action.steps σ T.forward)

module SortMap (a b c : Nat) where
  module M {n : Nat} = Instance a b (P.atom {n} (At.I6 b c))
  code : ∀ {n} → P.Code n
  code = M.code
  typed : ∀ {n} (Γ : N.Context n) → N.Typ Γ (P.expand code) M.classifier
  typed Γ = M.typed (At.scheme-typed Γ (At.I6 b c))
  forward : ∀ {n} → R.Steps (P.expand (code {n})) M.normal
  forward = M.forward
  product-normal : ∀ {n} → N.Term n
  product-normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
    (R.lam (R.var (fsuc fzero)) (R.pi (R.app (R.var (fsuc fzero)) (R.var fzero)) (R.U c))))
  product-forward : ∀ {n} → R.Steps (P.expand (code {n})) product-normal
  product-forward = R.steps-trans forward
    (R.steps-lam R.done (R.steps-lam R.done (R.steps-lam R.done (R.next R.beta R.done))))
