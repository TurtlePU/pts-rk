{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralDoubleKApply where

open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
open import FiniteSyntax using (Fin; fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralProgramSubstitution as Action
import NativeLiteralCatalogue as At
import NativeLiteralDoubleKPrefix as First
import NativeLiteralDoubleMap as Map
import NativeLiteralDoubleTypeMap as TypeMap
import NativeLiteralDoubleConstant as Constant
import NativeLiteralDoubleApplyInstance as Apply
import NativeLiteralSProductMetadata as Meta
import NativeLiteralConstantDomain as CD
import NativeTyping as N
import NativeSubstitution as Sub
import NativeAlgebra as A
import NativePreservation as Pres
import NativeConfluence as Conf
import NativeLeibniz as L
import BoundedReduction as R

data Prefix : Set where
  k1 k4 k5 : Prefix
  k17 k18 : Nat → Prefix
head : Prefix → First.Prefix
head k1 = First.k1
head k4 = First.k4
head k5 = First.k5
head (k17 q) = First.k17 q
head (k18 q) = First.k18 q
body : Nat → Nat → Prefix → First.Prefix
body z t k1 = First.k4
body z t k4 = First.k14 (suc (max z t))
body z t k5 = First.k17 (max (suc t) z)
body z t (k17 q) = First.k14 (suc z)
body z t (k18 q) = First.k17 zero
rank : Nat → Nat → Prefix → Nat
rank z t k1 = suc (max z t)
rank z t k4 = zero
rank z t k5 = suc z
rank z t (k17 q) = zero
rank z t (k18 q) = suc z

map₂ : ∀ {n} → Nat → Nat → N.Term n → N.Term n → N.Term n
map₂ a b h Z = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
  (R.app (R.shift (R.shift h))
    (R.app (R.app (R.shift (R.shift Z)) (R.var (fsuc fzero))) (R.var fzero))))
fold₂ : ∀ {n} → Nat → Nat → N.Term n → N.Term n
fold₂ a b F = R.lam (R.U a) (R.pi (R.pi (R.var fzero) (R.U b))
  (R.app (R.app (R.shift (R.shift F)) (R.var (fsuc fzero))) (R.var fzero)))

module Shapes {n : Nat} (a b z t : Nat) (tag : Prefix) (Z : N.Term n) where
  Y : N.Term n
  Y = At.subject (At.I6 a b)
  B : N.Term n
  B = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b)) (R.U t))
  C = map₂ a b (At.subject (First.Indices.head z t (body z t tag))) Z
  at1 : N.Term n → N.Term (suc n)
  at1 h = R.app (R.shift h) (R.var fzero)
  at2 : N.Term n → N.Term (suc (suc n))
  at2 h = R.app (R.app (R.shift (R.shift h)) (R.var (fsuc fzero))) (R.var fzero)
  at3 : N.Term n → N.Term (suc (suc (suc n)))
  at3 h = R.app (R.app (R.app (R.shift (R.shift (R.shift h)))
    (R.var (fsuc (fsuc fzero)))) (R.var (fsuc fzero))) (R.var fzero)
  f-classifier = Map.output a b (At.subject (First.Indices.family z t (head tag))) Z
  f-target = R.pi (R.U a) (R.pi (at1 Y) (R.pi (at2 B) (at3 C)))
  c-classifier = Map.output a b (At.subject (First.Indices.family z t (body z t tag))) Z
  c-target = R.pi (R.U a) (R.pi (at1 Y) (R.pi (at2 B) (R.U (rank z t tag))))
  hf-source = fold₂ a b (map₂ a b (At.subject (First.Indices.family z t (head tag))) Z)
  hf-target = R.lam (R.U a) (R.pi (at1 Y) (R.pi (at2 B) (at3 C)))

shift₂-replace : ∀ {m n} (σ : Fin m → N.Term n) (t : N.Term m)
  → R.replace (R.liftSubstitution (R.liftSubstitution σ)) (R.shift (R.shift t))
    ≡ R.shift (R.shift (R.replace σ t))
shift₂-replace σ t = A.replace-shift (R.liftSubstitution σ) (R.shift t)
  ∙ cong R.shift (A.replace-shift σ t)
shift₃-replace : ∀ {m n} (σ : Fin m → N.Term n) (t : N.Term m)
  → R.replace (R.liftSubstitution (R.liftSubstitution (R.liftSubstitution σ)))
    (R.shift (R.shift (R.shift t))) ≡ R.shift (R.shift (R.shift (R.replace σ t)))
shift₃-replace σ t = A.replace-shift (R.liftSubstitution (R.liftSubstitution σ)) (R.shift (R.shift t))
  ∙ cong R.shift (shift₂-replace σ t)
map₂-replace : ∀ {m n} (σ : Fin m → N.Term n) a b h Z
  → R.replace σ (map₂ a b h Z) ≡ map₂ a b (R.replace σ h) (R.replace σ Z)
map₂-replace σ a b h Z = cong (R.lam (R.U a)) (cong (R.lam (R.pi (R.var fzero) (R.U b)))
  (cong₂ R.app (shift₂-replace σ h)
    (cong (λ z → R.app (R.app z (R.var (fsuc fzero))) (R.var fzero)) (shift₂-replace σ Z))))
fold₂-replace : ∀ {m n} (σ : Fin m → N.Term n) a b F
  → R.replace σ (fold₂ a b F) ≡ fold₂ a b (R.replace σ F)
fold₂-replace σ a b F = cong (R.lam (R.U a)) (cong (R.pi (R.pi (R.var fzero) (R.U b)))
  (cong (λ z → R.app (R.app z (R.var (fsuc fzero))) (R.var fzero)) (shift₂-replace σ F)))
output-replace : ∀ {m n} (σ : Fin m → N.Term n) a b h Z
  → R.replace σ (Map.output a b h Z) ≡ Map.output a b (R.replace σ h) (R.replace σ Z)
output-replace σ a b h Z = cong (R.pi (R.U a)) (cong (R.pi (R.pi (R.var fzero) (R.U b)))
  (cong₂ R.app (shift₂-replace σ h)
    (cong (λ z → R.app (R.app z (R.var (fsuc fzero))) (R.var fzero)) (shift₂-replace σ Z))))
module Natural (a b z t : Nat) (tag : Prefix) where
  map-head : ∀ {m n} (σ : Fin m → N.Term n) h (Z : N.Term m)
    → R.replace σ (map₂ a b (At.subject h) Z) ≡ map₂ a b (At.subject h) (R.replace σ Z)
  map-head σ h Z = map₂-replace σ a b (At.subject h) Z
    ∙ cong (λ h′ → map₂ a b h′ (R.replace σ Z)) (Action.atom-replace σ h)
  f-classifier : ∀ {m n} (σ : Fin m → N.Term n) (Z : N.Term m)
    → R.replace σ (Shapes.f-classifier a b z t tag Z) ≡ Shapes.f-classifier a b z t tag (R.replace σ Z)
  f-classifier σ Z = output-replace σ a b (At.subject (First.Indices.family z t (head tag))) Z
    ∙ cong (λ h′ → Map.output a b h′ (R.replace σ Z)) (Action.atom-replace σ (First.Indices.family z t (head tag)))
  c-classifier : ∀ {m n} (σ : Fin m → N.Term n) (Z : N.Term m)
    → R.replace σ (Shapes.c-classifier a b z t tag Z) ≡ Shapes.c-classifier a b z t tag (R.replace σ Z)
  c-classifier σ Z = output-replace σ a b (At.subject (First.Indices.family z t (body z t tag))) Z
    ∙ cong (λ h′ → Map.output a b h′ (R.replace σ Z)) (Action.atom-replace σ (First.Indices.family z t (body z t tag)))
  f-target : ∀ {m n} (σ : Fin m → N.Term n) (Z : N.Term m)
    → R.replace σ (Shapes.f-target a b z t tag Z) ≡ Shapes.f-target a b z t tag (R.replace σ Z)
  f-target σ Z = cong (R.pi (R.U a)) (cong (R.pi (Shapes.at1 a b z t tag (R.replace σ Z) (At.subject (At.I6 a b))))
    (cong (R.pi (Shapes.at2 a b z t tag (R.replace σ Z) (Shapes.B a b z t tag (R.replace σ Z))))
      (cong (λ h′ → R.app (R.app (R.app h′ (R.var (fsuc (fsuc fzero)))) (R.var (fsuc fzero))) (R.var fzero))
        (shift₃-replace σ (Shapes.C a b z t tag Z)
          ∙ cong (λ h′ → R.shift (R.shift (R.shift h′))) (map-head σ (First.Indices.head z t (body z t tag)) Z)))))
  c-target : ∀ {m n} (σ : Fin m → N.Term n) (Z : N.Term m)
    → R.replace σ (Shapes.c-target a b z t tag Z) ≡ Shapes.c-target a b z t tag (R.replace σ Z)
  c-target σ Z = refl
  hf-source : ∀ {m n} (σ : Fin m → N.Term n) (Z : N.Term m)
    → R.replace σ (Shapes.hf-source a b z t tag Z) ≡ Shapes.hf-source a b z t tag (R.replace σ Z)
  hf-source σ Z = fold₂-replace σ a b (map₂ a b (At.subject (First.Indices.family z t (head tag))) Z)
    ∙ cong (fold₂ a b) (map-head σ (First.Indices.family z t (head tag)) Z)
  hf-target : ∀ {m n} (σ : Fin m → N.Term n) (Z : N.Term m)
    → R.replace σ (Shapes.hf-target a b z t tag Z) ≡ Shapes.hf-target a b z t tag (R.replace σ Z)
  hf-target σ Z = cong (R.lam (R.U a)) (cong (R.pi (Shapes.at1 a b z t tag (R.replace σ Z) (At.subject (At.I6 a b))))
    (cong (R.pi (Shapes.at2 a b z t tag (R.replace σ Z) (Shapes.B a b z t tag (R.replace σ Z))))
      (cong (λ h′ → R.app (R.app (R.app h′ (R.var (fsuc (fsuc fzero)))) (R.var (fsuc fzero))) (R.var fzero))
        (shift₃-replace σ (Shapes.C a b z t tag Z)
          ∙ cong (λ h′ → R.shift (R.shift (R.shift h′))) (map-head σ (First.Indices.head z t (body z t tag)) Z)))))

module Related (a b z t : Nat) where
  f : (tag : Prefix) (Z : N.Term zero) → N.Beta (Shapes.f-classifier a b z t tag Z) (Shapes.f-target a b z t tag Z)
  f k1 Z = subst2 N.Beta (Natural.f-classifier a b z t k1 (R.single Z) (R.var fzero))
    (Natural.f-target a b z t k1 (R.single Z) (R.var fzero)) (A.beta-replace (R.single Z) (CD.beta-rounds 8 {T = Shapes.f-classifier a b z t k1 (R.var fzero)} {V = Shapes.f-target a b z t k1 (R.var fzero)} refl))
  f k4 Z = subst2 N.Beta (Natural.f-classifier a b z t k4 (R.single Z) (R.var fzero))
    (Natural.f-target a b z t k4 (R.single Z) (R.var fzero)) (A.beta-replace (R.single Z) (CD.beta-rounds 8 {T = Shapes.f-classifier a b z t k4 (R.var fzero)} {V = Shapes.f-target a b z t k4 (R.var fzero)} refl))
  f k5 Z = subst2 N.Beta (Natural.f-classifier a b z t k5 (R.single Z) (R.var fzero))
    (Natural.f-target a b z t k5 (R.single Z) (R.var fzero)) (A.beta-replace (R.single Z) (CD.beta-rounds 8 {T = Shapes.f-classifier a b z t k5 (R.var fzero)} {V = Shapes.f-target a b z t k5 (R.var fzero)} refl))
  f (k17 q) Z = subst2 N.Beta (Natural.f-classifier a b z t (k17 q) (R.single Z) (R.var fzero))
    (Natural.f-target a b z t (k17 q) (R.single Z) (R.var fzero)) (A.beta-replace (R.single Z) (CD.beta-rounds 8 {T = Shapes.f-classifier a b z t (k17 q) (R.var fzero)} {V = Shapes.f-target a b z t (k17 q) (R.var fzero)} refl))
  f (k18 q) Z = subst2 N.Beta (Natural.f-classifier a b z t (k18 q) (R.single Z) (R.var fzero))
    (Natural.f-target a b z t (k18 q) (R.single Z) (R.var fzero)) (A.beta-replace (R.single Z) (CD.beta-rounds 8 {T = Shapes.f-classifier a b z t (k18 q) (R.var fzero)} {V = Shapes.f-target a b z t (k18 q) (R.var fzero)} refl))
  c : (tag : Prefix) (Z : N.Term zero) → N.Beta (Shapes.c-classifier a b z t tag Z) (Shapes.c-target a b z t tag Z)
  c k1 Z = subst2 N.Beta (Natural.c-classifier a b z t k1 (R.single Z) (R.var fzero))
    (Natural.c-target a b z t k1 (R.single Z) (R.var fzero)) (A.beta-replace (R.single Z) (CD.beta-rounds 8 {T = Shapes.c-classifier a b z t k1 (R.var fzero)} {V = Shapes.c-target a b z t k1 (R.var fzero)} refl))
  c k4 Z = subst2 N.Beta (Natural.c-classifier a b z t k4 (R.single Z) (R.var fzero))
    (Natural.c-target a b z t k4 (R.single Z) (R.var fzero)) (A.beta-replace (R.single Z) (CD.beta-rounds 8 {T = Shapes.c-classifier a b z t k4 (R.var fzero)} {V = Shapes.c-target a b z t k4 (R.var fzero)} refl))
  c k5 Z = subst2 N.Beta (Natural.c-classifier a b z t k5 (R.single Z) (R.var fzero))
    (Natural.c-target a b z t k5 (R.single Z) (R.var fzero)) (A.beta-replace (R.single Z) (CD.beta-rounds 8 {T = Shapes.c-classifier a b z t k5 (R.var fzero)} {V = Shapes.c-target a b z t k5 (R.var fzero)} refl))
  c (k17 q) Z = subst2 N.Beta (Natural.c-classifier a b z t (k17 q) (R.single Z) (R.var fzero))
    (Natural.c-target a b z t (k17 q) (R.single Z) (R.var fzero)) (A.beta-replace (R.single Z) (CD.beta-rounds 8 {T = Shapes.c-classifier a b z t (k17 q) (R.var fzero)} {V = Shapes.c-target a b z t (k17 q) (R.var fzero)} refl))
  c (k18 q) Z = subst2 N.Beta (Natural.c-classifier a b z t (k18 q) (R.single Z) (R.var fzero))
    (Natural.c-target a b z t (k18 q) (R.single Z) (R.var fzero)) (A.beta-replace (R.single Z) (CD.beta-rounds 8 {T = Shapes.c-classifier a b z t (k18 q) (R.var fzero)} {V = Shapes.c-target a b z t (k18 q) (R.var fzero)} refl))
  hf : (tag : Prefix) (Z : N.Term zero) → N.Beta (Shapes.hf-source a b z t tag Z) (Shapes.hf-target a b z t tag Z)
  hf k1 Z = subst2 N.Beta (Natural.hf-source a b z t k1 (R.single Z) (R.var fzero))
    (Natural.hf-target a b z t k1 (R.single Z) (R.var fzero)) (A.beta-replace (R.single Z) (CD.beta-rounds 8 {T = Shapes.hf-source a b z t k1 (R.var fzero)} {V = Shapes.hf-target a b z t k1 (R.var fzero)} refl))
  hf k4 Z = subst2 N.Beta (Natural.hf-source a b z t k4 (R.single Z) (R.var fzero))
    (Natural.hf-target a b z t k4 (R.single Z) (R.var fzero)) (A.beta-replace (R.single Z) (CD.beta-rounds 8 {T = Shapes.hf-source a b z t k4 (R.var fzero)} {V = Shapes.hf-target a b z t k4 (R.var fzero)} refl))
  hf k5 Z = subst2 N.Beta (Natural.hf-source a b z t k5 (R.single Z) (R.var fzero))
    (Natural.hf-target a b z t k5 (R.single Z) (R.var fzero)) (A.beta-replace (R.single Z) (CD.beta-rounds 8 {T = Shapes.hf-source a b z t k5 (R.var fzero)} {V = Shapes.hf-target a b z t k5 (R.var fzero)} refl))
  hf (k17 q) Z = subst2 N.Beta (Natural.hf-source a b z t (k17 q) (R.single Z) (R.var fzero))
    (Natural.hf-target a b z t (k17 q) (R.single Z) (R.var fzero)) (A.beta-replace (R.single Z) (CD.beta-rounds 8 {T = Shapes.hf-source a b z t (k17 q) (R.var fzero)} {V = Shapes.hf-target a b z t (k17 q) (R.var fzero)} refl))
  hf (k18 q) Z = subst2 N.Beta (Natural.hf-source a b z t (k18 q) (R.single Z) (R.var fzero))
    (Natural.hf-target a b z t (k18 q) (R.single Z) (R.var fzero)) (A.beta-replace (R.single Z) (CD.beta-rounds 8 {T = Shapes.hf-source a b z t (k18 q) (R.var fzero)} {V = Shapes.hf-target a b z t (k18 q) (R.var fzero)} refl))

module Build (a b z t : Nat) (Z D : P.Code zero)
  (hZ : N.Typ N.empty (P.expand Z) (Map.input a b (R.U z)))
  (hD : N.Typ N.empty (P.expand D) (Map.input a b (R.U t))) (tag : Prefix) where
  r = rank z t tag
  X Y : P.Code zero
  X = P.universe a
  Y = P.atom (At.I6 a b)
  module B where
    code = Constant.Instance.code a b zero (P.universe zero) (P.universe t)
    typed = Constant.Instance.typed a b zero (P.universe zero) (P.universe t) (N.universe zero) (N.universe t)
    normal = Constant.Instance.normal a b zero (P.universe zero) (P.universe t)
    forward = Constant.Instance.forward a b zero (P.universe zero) (P.universe t)
  module C where
    code = First.Build.code a b z t Z hZ (body z t tag)
    typed = First.Build.typed a b z t Z hZ (body z t tag)
    normal = First.Build.normal a b z t Z hZ (body z t tag)
    forward = First.Build.forward a b z t Z hZ (body z t tag)
  module F where
    code = First.Build.code a b z t Z hZ (head tag)
    typed = First.Build.typed a b z t Z hZ (head tag)
    normal = First.Build.normal a b z t Z hZ (head tag)
    forward = First.Build.forward a b z t Z hZ (head tag)
  module HC where
    inner = Constant.Instance.code a b zero (P.universe 1) (P.atom (At.P5 t r))
    inner-typed = Constant.Instance.typed a b zero (P.universe 1) (P.atom (At.P5 t r))
      (N.universe 1) (At.scheme-typed N.empty (At.P5 t r))
    inner-forward = Constant.Instance.forward a b zero (P.universe 1) (P.atom (At.P5 t r))
    code = Meta.Fold.code a b 1 inner
    typed = Meta.Fold.typed a b 1 inner inner-typed
    normal = Meta.folded a b (Constant.Instance.normal a b zero (P.universe 1) (P.atom (At.P5 t r)))
    forward = Meta.Fold.forward a b 1 inner inner-forward
  module HF where
    k = First.Indices.rank z t (head tag)
    h : P.Code zero
    h = P.atom (First.Indices.family z t (head tag))
    hh : N.Typ N.empty (P.expand h) (L.arrow (R.U z) (R.U k))
    hh = First.Indices.family-typed z t (head tag)
    inner = TypeMap.Build.code a b z k h Z hh hZ
    inner-typed = TypeMap.Build.typed a b z k h Z hh hZ
    inner-normal = TypeMap.Build.normal a b z k h Z hh hZ
    inner-forward = TypeMap.Build.forward a b z k h Z hh hZ
    code = Meta.Fold.code a b k inner
    typed = Meta.Fold.typed a b k inner inner-typed
    normal = Meta.folded a b inner-normal
    forward = Meta.Fold.forward a b k inner inner-forward
  HG = P.atom {n = zero} (At.P3 a b t)
  module Targets = Apply.Targets zero (suc a) zero r (P.expand X) (P.expand Y) B.normal C.normal F.normal (P.expand D)
  hX = N.universe {Γ = N.empty} a
  hY = At.scheme-typed N.empty (At.I6 a b)
  hB = N.conversion (Pres.subject-reductions N.wf-empty B.typed B.forward)
    (Targets.B-sorted hX hY) (CD.beta-rounds 4 refl)
  hC = N.conversion (Pres.subject-reductions N.wf-empty C.typed C.forward)
    (Targets.C-sorted hX hY hB) (Related.c a b z t tag (P.expand Z))
  hf = N.conversion (Pres.subject-reductions N.wf-empty F.typed F.forward)
    (Targets.f-sorted hX hY hB hC) (Related.f a b z t tag (P.expand Z))
  hg = N.conversion hD (Targets.g-sorted hX hY hB) (CD.beta-rounds 4 refl)
  native = Targets.native-inputs hX hY hB hC hf hg
  pX = Apply.forward-program X (_ , hX) R.done
  pY = Apply.forward-program Y (_ , hY) R.done
  pB = Apply.forward-program B.code (_ , B.typed) B.forward
  pC = Apply.forward-program C.code (_ , C.typed) C.forward
  pf = Apply.forward-program F.code (_ , F.typed) F.forward
  pg = Apply.forward-program D (_ , hD) R.done
  hc : Apply.Convertible Targets.hc
  hc = Apply.converted-program HC.code (_ , HC.typed)
    (N.beta-trans (Conf.steps-beta HC.forward) (CD.beta-rounds 8 refl))
  hf′ : Apply.Convertible Targets.hf
  hf′ = Apply.converted-program HF.code (_ , HF.typed)
    (N.beta-trans (Conf.steps-beta HF.forward) (Related.hf a b z t tag (P.expand Z)))
  hg′ : Apply.Convertible Targets.hg
  hg′ = Apply.converted-program HG (_ , At.scheme-typed N.empty (At.P3 a b t)) (CD.beta-rounds 8 refl)
  code = Apply.Instance.code zero (suc a) zero r (P.expand X) (P.expand Y) B.normal C.normal F.normal (P.expand D)
    native pX pY pB pC pf pg hc hf′ hg′
  classifier = Targets.classifier
  normal = Targets.normal
  typed : N.Typ N.empty (P.expand code) classifier
  typed = Apply.Instance.typed zero (suc a) zero r (P.expand X) (P.expand Y) B.normal C.normal F.normal (P.expand D)
    native pX pY pB pC pf pg hc hf′ hg′
  forward : R.Steps (P.expand code) normal
  forward = Apply.Instance.forward zero (suc a) zero r (P.expand X) (P.expand Y) B.normal C.normal F.normal (P.expand D)
    native pX pY pB pC pf pg hc hf′ hg′
