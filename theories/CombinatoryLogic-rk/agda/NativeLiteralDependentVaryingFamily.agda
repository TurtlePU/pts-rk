{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralDependentVaryingFamily where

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
import NativeLiteralComposition as Comp
import NativeLiteralDependentComposition as Dep
import NativeLiteralPointwise as W
import NativeLiteralVaryingFamily as VF
import NativeLiteralVaryingValue as VV
import NativeLiteralProductFamily as PF
import NativeTyping as N
import NativeAlgebra as A
import NativeLeibniz as L
import NativeSubstitution as Sub
import BoundedReduction as R

import NativeLiteralDependentVaryingComposition as DVC
family-sort : ∀ {n} → N.Term n → N.Term n → N.Term n → Nat → N.Term n
family-sort X A D c = R.pi X (R.pi
  (L.arrow (R.app (R.shift A) (R.var fzero)) (R.app (R.shift D) (R.var fzero))) (R.U c))
family-sort-replace : ∀ {m n} (σ : Fin m → N.Term n) X A D c
  → R.replace σ (family-sort X A D c) ≡ family-sort (R.replace σ X) (R.replace σ A) (R.replace σ D) c
family-sort-replace σ X A D c = cong (λ z → R.pi (R.replace σ X) (R.pi z (R.U c)))
  (L.arrow-replace (R.liftSubstitution σ) (R.app (R.shift A) (R.var fzero)) (R.app (R.shift D) (R.var fzero))
    ∙ cong₂ L.arrow (cong (λ z → R.app z (R.var fzero)) (A.replace-shift σ A))
      (cong (λ z → R.app z (R.var fzero)) (A.replace-shift σ D)))

family-normal : ∀ {n} → N.Term n → N.Term n → N.Term n → N.Term n → N.Term n
family-normal X A D E = R.lam X
  (R.lam (L.arrow (R.app (R.shift A) (R.var fzero)) (R.app (R.shift D) (R.var fzero)))
    (R.pi (R.app (R.shift (R.shift A)) (R.var (fsuc fzero)))
      (R.app (R.app (R.shift (R.shift (R.shift E))) (R.var (fsuc (fsuc fzero))))
        (R.app (R.var (fsuc fzero)) (R.var fzero)))))
family-normal-replace : ∀ {m n} (σ : Fin m → N.Term n) X A D E
  → R.replace σ (family-normal X A D E) ≡ family-normal (R.replace σ X) (R.replace σ A) (R.replace σ D) (R.replace σ E)
family-normal-replace σ X A D E = cong (R.lam (R.replace σ X))
  (cong₂ R.lam
    (L.arrow-replace (R.liftSubstitution σ) (R.app (R.shift A) (R.var fzero)) (R.app (R.shift D) (R.var fzero))
      ∙ cong₂ L.arrow (cong (λ z → R.app z (R.var fzero)) (A.replace-shift σ A))
        (cong (λ z → R.app z (R.var fzero)) (A.replace-shift σ D)))
    (cong₂ R.pi
      (cong (λ z → R.app z (R.var (fsuc fzero)))
        (A.replace-shift (R.liftSubstitution σ) (R.shift A) ∙ cong R.shift (A.replace-shift σ A)))
      (cong (λ z → R.app (R.app z (R.var (fsuc (fsuc fzero)))) (R.app (R.var (fsuc fzero)) (R.var fzero)))
        (A.replace-shift (R.liftSubstitution (R.liftSubstitution σ)) (R.shift (R.shift E))
          ∙ cong R.shift (A.replace-shift (R.liftSubstitution σ) (R.shift E)
            ∙ cong R.shift (A.replace-shift σ E))))))

module FamilyRecipe {n : Nat} (u a d e : Nat) (X A D E f : P.Code n) where
  module Q = DVC.Recipe u a d e X A D E f
  rs = Q.rs
  rank5 = St.suffix-rank rs e (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))
  m51 = St.suffix-rank (St.take-ranks rs (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) zero (fsuc (fzero))
  m52 = St.suffix-rank (St.take-ranks rs (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) zero (fsuc (fsuc (fzero)))
  m53 = St.suffix-rank (St.take-ranks rs (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) zero (fsuc (fsuc (fsuc (fzero))))
  m54 = St.suffix-rank (St.take-ranks rs (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) zero (fsuc (fsuc (fsuc (fsuc (fzero)))))
  module Lift7 = Dep.Instance u zero (m51) X (P.universe a)
    (P.atom (At.S19 a d e rank5)) (P.atom (At.S7 a d e zero)) A
  module Lift20 = Dep.Instance u zero (suc (suc a)) X (P.universe a)
    (P.atom (At.P3 a d m52)) (P.atom (At.S20 a d e rank5)) A
  module Lift21 = Dep.Instance u zero (Q.sort-rank1) X (P.universe a)
    (P.atom (At.S10 a d e m53)) (P.atom (At.S21 a d e rank5)) A
  module Lift11c = Dep.Instance u zero (suc (suc a)) X (P.universe a)
    (P.atom (At.P3 a d Q.meta-rank)) (P.atom (At.S11 a d e m53)) A
  module Lift22 = Dep.Instance u zero (Q.sort4-rank1) X (P.universe a)
    (P.atom (At.S14 a d e m54)) (P.atom (At.S22 a d e rank5)) A
  module Lift15c = Dep.Instance u zero (suc (suc a)) X (P.universe a)
    (P.atom (At.P3 a d Q.meta4-rank)) (P.atom (At.S15 a d e m54)) A
  module Lift16c = Dep.Instance u zero (Q.sort-rank1) X (P.universe a)
    (P.atom (At.S10 a d e Q.meta3-rank)) (P.atom (At.S16 a d e m54)) A
  module B7 where
    s : P.Code n
    s = P.atom (At.S1 u (suc a) (m52) zero)
    p1 = P.apply s X
    p2 = P.apply p1 Q.Bdomain.program
    p3 = P.apply p2 Lift20.code
    p4 = P.apply p3 Lift7.code
    code = P.apply p4 Q.Binner.code
  module B21 where
    s : P.Code n
    s = P.atom (At.S1 u (suc a) (Q.meta-rank) zero)
    p1 = P.apply s X
    p2 = P.apply p1 Q.Bdomain.program
    p3 = P.apply p2 Lift11c.code
    p4 = P.apply p3 Lift21.code
    code = P.apply p4 Q.Binner.code
  module C7 where
    s : P.Code n
    s = P.atom (At.S1 u (Q.rCD) (m53) zero)
    p1 = P.apply s X
    p2 = P.apply p1 Q.Cdomain.code
    p3 = P.apply p2 B21.code
    p4 = P.apply p3 B7.code
    code = P.apply p4 Q.Cinner.code
  module B22 where
    s : P.Code n
    s = P.atom (At.S1 u (suc a) (Q.meta4-rank) zero)
    p1 = P.apply s X
    p2 = P.apply p1 Q.Bdomain.program
    p3 = P.apply p2 Lift15c.code
    p4 = P.apply p3 Lift22.code
    code = P.apply p4 Q.Binner.code
  module B16 where
    s : P.Code n
    s = P.atom (At.S1 u (suc a) (Q.meta-rank) zero)
    p1 = P.apply s X
    p2 = P.apply p1 Q.Bdomain.program
    p3 = P.apply p2 Q.Lift11b.code
    p4 = P.apply p3 Lift16c.code
    code = P.apply p4 Q.Binner.code
  module C22 where
    s : P.Code n
    s = P.atom (At.S1 u (Q.rCD) (Q.meta3-rank) zero)
    p1 = P.apply s X
    p2 = P.apply p1 Q.Cdomain.code
    p3 = P.apply p2 B16.code
    p4 = P.apply p3 B22.code
    code = P.apply p4 Q.Cinner.code
  module F7 where
    s : P.Code n
    s = P.atom (At.S1 u (Q.rFD) (m54) zero)
    p1 = P.apply s X
    p2 = P.apply p1 Q.Fdomain.code
    p3 = P.apply p2 C22.code
    p4 = P.apply p3 C7.code
    code = P.apply p4 Q.Finner.code
  code = F7.code

module FamilyTemplate (u a d e : Nat) where
  module T = DVC.Template u a d e
  open T public using (Γ; wf; X; A; D; E; f; hX; hA; hD; hE; hf)
  module F = FamilyRecipe u a d e X A D E f
  hLift7 = F.Lift7.typed hX (N.universe a) (At.scheme-typed Γ (At.S19 a d e F.rank5))
    (N.conversion (At.scheme-typed Γ (At.S7 a d e zero))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.S19 a d e F.rank5))) (CD.beta-rounds 4 refl)) hA
  hLift20 = F.Lift20.typed hX (N.universe a) (At.scheme-typed Γ (At.P3 a d F.m52))
    (N.conversion (At.scheme-typed Γ (At.S20 a d e F.rank5))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.P3 a d F.m52))) (CD.beta-rounds 4 refl)) hA
  hLift21 = F.Lift21.typed hX (N.universe a) (At.scheme-typed Γ (At.S10 a d e F.m53))
    (N.conversion (At.scheme-typed Γ (At.S21 a d e F.rank5))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.S10 a d e F.m53))) (CD.beta-rounds 4 refl)) hA
  hLift11c = F.Lift11c.typed hX (N.universe a) (At.scheme-typed Γ (At.P3 a d T.Q.meta-rank))
    (N.conversion (At.scheme-typed Γ (At.S11 a d e F.m53))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.P3 a d T.Q.meta-rank))) (CD.beta-rounds 4 refl)) hA
  hLift22 = F.Lift22.typed hX (N.universe a) (At.scheme-typed Γ (At.S14 a d e F.m54))
    (N.conversion (At.scheme-typed Γ (At.S22 a d e F.rank5))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.S14 a d e F.m54))) (CD.beta-rounds 4 refl)) hA
  hLift15c = F.Lift15c.typed hX (N.universe a) (At.scheme-typed Γ (At.P3 a d T.Q.meta4-rank))
    (N.conversion (At.scheme-typed Γ (At.S15 a d e F.m54))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.P3 a d T.Q.meta4-rank))) (CD.beta-rounds 4 refl)) hA
  hLift16c = F.Lift16c.typed hX (N.universe a) (At.scheme-typed Γ (At.S10 a d e T.Q.meta3-rank))
    (N.conversion (At.scheme-typed Γ (At.S16 a d e F.m54))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.S10 a d e T.Q.meta3-rank))) (CD.beta-rounds 4 refl)) hA
  B7-typed : P.Typed Γ F.B7.code
  B7-typed = h5
    where
    h0 : P.Typed Γ F.B7.s
    h0 = At.classifier (At.S1 u (suc a) (F.m52) zero) , At.scheme-typed Γ (At.S1 u (suc a) (F.m52) zero)
    h1 : P.Typed Γ F.B7.p1
    h1 = P.apply-forward {f = F.B7.s} {x = X} wf h0 (hX)
      R.done N.beta-refl
    h2 : P.Typed Γ F.B7.p2
    h2 = P.apply-forward {f = F.B7.p1} {x = F.Q.Bdomain.program} wf h1 (T.hBdomain)
      (R.rounds-sound 32 (P.expand F.B7.p1)) (CD.beta-rounds 32 refl)
    h3 : P.Typed Γ F.B7.p3
    h3 = P.apply-forward {f = F.B7.p2} {x = F.Lift20.code} wf h2 (hLift20)
      (R.rounds-sound 32 (P.expand F.B7.p2)) (CD.beta-rounds 32 refl)
    h4 : P.Typed Γ F.B7.p4
    h4 = P.apply-forward {f = F.B7.p3} {x = F.Lift7.code} wf h3 (hLift7)
      (R.rounds-sound 32 (P.expand F.B7.p3)) (CD.beta-rounds 32 refl)
    h5 : P.Typed Γ F.B7.code
    h5 = P.apply-forward {f = F.B7.p4} {x = F.Q.Binner.code} wf h4 (T.hBinner)
      (R.rounds-sound 32 (P.expand F.B7.p4)) (CD.beta-rounds 32 refl)
  B21-typed : P.Typed Γ F.B21.code
  B21-typed = h5
    where
    h0 : P.Typed Γ F.B21.s
    h0 = At.classifier (At.S1 u (suc a) (T.Q.meta-rank) zero) , At.scheme-typed Γ (At.S1 u (suc a) (T.Q.meta-rank) zero)
    h1 : P.Typed Γ F.B21.p1
    h1 = P.apply-forward {f = F.B21.s} {x = X} wf h0 (hX)
      R.done N.beta-refl
    h2 : P.Typed Γ F.B21.p2
    h2 = P.apply-forward {f = F.B21.p1} {x = F.Q.Bdomain.program} wf h1 (T.hBdomain)
      (R.rounds-sound 32 (P.expand F.B21.p1)) (CD.beta-rounds 32 refl)
    h3 : P.Typed Γ F.B21.p3
    h3 = P.apply-forward {f = F.B21.p2} {x = F.Lift11c.code} wf h2 (hLift11c)
      (R.rounds-sound 32 (P.expand F.B21.p2)) (CD.beta-rounds 32 refl)
    h4 : P.Typed Γ F.B21.p4
    h4 = P.apply-forward {f = F.B21.p3} {x = F.Lift21.code} wf h3 (hLift21)
      (R.rounds-sound 32 (P.expand F.B21.p3)) (CD.beta-rounds 32 refl)
    h5 : P.Typed Γ F.B21.code
    h5 = P.apply-forward {f = F.B21.p4} {x = F.Q.Binner.code} wf h4 (T.hBinner)
      (R.rounds-sound 32 (P.expand F.B21.p4)) (CD.beta-rounds 32 refl)
  C7-typed : P.Typed Γ F.C7.code
  C7-typed = h5
    where
    h0 : P.Typed Γ F.C7.s
    h0 = At.classifier (At.S1 u (T.Q.rCD) (F.m53) zero) , At.scheme-typed Γ (At.S1 u (T.Q.rCD) (F.m53) zero)
    h1 : P.Typed Γ F.C7.p1
    h1 = P.apply-forward {f = F.C7.s} {x = X} wf h0 (hX)
      R.done N.beta-refl
    h2 : P.Typed Γ F.C7.p2
    h2 = P.apply-forward {f = F.C7.p1} {x = F.Q.Cdomain.code} wf h1 (T.hCdomain)
      (R.rounds-sound 32 (P.expand F.C7.p1)) (CD.beta-rounds 32 refl)
    h3 : P.Typed Γ F.C7.p3
    h3 = P.apply-forward {f = F.C7.p2} {x = F.B21.code} wf h2 (snd B21-typed)
      (R.rounds-sound 32 (P.expand F.C7.p2)) (CD.beta-rounds 32 refl)
    h4 : P.Typed Γ F.C7.p4
    h4 = P.apply-forward {f = F.C7.p3} {x = F.B7.code} wf h3 (snd B7-typed)
      (R.rounds-sound 32 (P.expand F.C7.p3)) (CD.beta-rounds 32 refl)
    h5 : P.Typed Γ F.C7.code
    h5 = P.apply-forward {f = F.C7.p4} {x = F.Q.Cinner.code} wf h4 (T.hCinner)
      (R.rounds-sound 32 (P.expand F.C7.p4)) (CD.beta-rounds 32 refl)
  B22-typed : P.Typed Γ F.B22.code
  B22-typed = h5
    where
    h0 : P.Typed Γ F.B22.s
    h0 = At.classifier (At.S1 u (suc a) (T.Q.meta4-rank) zero) , At.scheme-typed Γ (At.S1 u (suc a) (T.Q.meta4-rank) zero)
    h1 : P.Typed Γ F.B22.p1
    h1 = P.apply-forward {f = F.B22.s} {x = X} wf h0 (hX)
      R.done N.beta-refl
    h2 : P.Typed Γ F.B22.p2
    h2 = P.apply-forward {f = F.B22.p1} {x = F.Q.Bdomain.program} wf h1 (T.hBdomain)
      (R.rounds-sound 32 (P.expand F.B22.p1)) (CD.beta-rounds 32 refl)
    h3 : P.Typed Γ F.B22.p3
    h3 = P.apply-forward {f = F.B22.p2} {x = F.Lift15c.code} wf h2 (hLift15c)
      (R.rounds-sound 32 (P.expand F.B22.p2)) (CD.beta-rounds 32 refl)
    h4 : P.Typed Γ F.B22.p4
    h4 = P.apply-forward {f = F.B22.p3} {x = F.Lift22.code} wf h3 (hLift22)
      (R.rounds-sound 32 (P.expand F.B22.p3)) (CD.beta-rounds 32 refl)
    h5 : P.Typed Γ F.B22.code
    h5 = P.apply-forward {f = F.B22.p4} {x = F.Q.Binner.code} wf h4 (T.hBinner)
      (R.rounds-sound 32 (P.expand F.B22.p4)) (CD.beta-rounds 32 refl)
  B16-typed : P.Typed Γ F.B16.code
  B16-typed = h5
    where
    h0 : P.Typed Γ F.B16.s
    h0 = At.classifier (At.S1 u (suc a) (T.Q.meta-rank) zero) , At.scheme-typed Γ (At.S1 u (suc a) (T.Q.meta-rank) zero)
    h1 : P.Typed Γ F.B16.p1
    h1 = P.apply-forward {f = F.B16.s} {x = X} wf h0 (hX)
      R.done N.beta-refl
    h2 : P.Typed Γ F.B16.p2
    h2 = P.apply-forward {f = F.B16.p1} {x = F.Q.Bdomain.program} wf h1 (T.hBdomain)
      (R.rounds-sound 32 (P.expand F.B16.p1)) (CD.beta-rounds 32 refl)
    h3 : P.Typed Γ F.B16.p3
    h3 = P.apply-forward {f = F.B16.p2} {x = F.Q.Lift11b.code} wf h2 (T.hLift11b)
      (R.rounds-sound 32 (P.expand F.B16.p2)) (CD.beta-rounds 32 refl)
    h4 : P.Typed Γ F.B16.p4
    h4 = P.apply-forward {f = F.B16.p3} {x = F.Lift16c.code} wf h3 (hLift16c)
      (R.rounds-sound 32 (P.expand F.B16.p3)) (CD.beta-rounds 32 refl)
    h5 : P.Typed Γ F.B16.code
    h5 = P.apply-forward {f = F.B16.p4} {x = F.Q.Binner.code} wf h4 (T.hBinner)
      (R.rounds-sound 32 (P.expand F.B16.p4)) (CD.beta-rounds 32 refl)
  C22-typed : P.Typed Γ F.C22.code
  C22-typed = h5
    where
    h0 : P.Typed Γ F.C22.s
    h0 = At.classifier (At.S1 u (T.Q.rCD) (T.Q.meta3-rank) zero) , At.scheme-typed Γ (At.S1 u (T.Q.rCD) (T.Q.meta3-rank) zero)
    h1 : P.Typed Γ F.C22.p1
    h1 = P.apply-forward {f = F.C22.s} {x = X} wf h0 (hX)
      R.done N.beta-refl
    h2 : P.Typed Γ F.C22.p2
    h2 = P.apply-forward {f = F.C22.p1} {x = F.Q.Cdomain.code} wf h1 (T.hCdomain)
      (R.rounds-sound 32 (P.expand F.C22.p1)) (CD.beta-rounds 32 refl)
    h3 : P.Typed Γ F.C22.p3
    h3 = P.apply-forward {f = F.C22.p2} {x = F.B16.code} wf h2 (snd B16-typed)
      (R.rounds-sound 32 (P.expand F.C22.p2)) (CD.beta-rounds 32 refl)
    h4 : P.Typed Γ F.C22.p4
    h4 = P.apply-forward {f = F.C22.p3} {x = F.B22.code} wf h3 (snd B22-typed)
      (R.rounds-sound 32 (P.expand F.C22.p3)) (CD.beta-rounds 32 refl)
    h5 : P.Typed Γ F.C22.code
    h5 = P.apply-forward {f = F.C22.p4} {x = F.Q.Cinner.code} wf h4 (T.hCinner)
      (R.rounds-sound 32 (P.expand F.C22.p4)) (CD.beta-rounds 32 refl)
  F7-typed : P.Typed Γ F.F7.code
  F7-typed = h5
    where
    h0 : P.Typed Γ F.F7.s
    h0 = At.classifier (At.S1 u (T.Q.rFD) (F.m54) zero) , At.scheme-typed Γ (At.S1 u (T.Q.rFD) (F.m54) zero)
    h1 : P.Typed Γ F.F7.p1
    h1 = P.apply-forward {f = F.F7.s} {x = X} wf h0 (hX)
      R.done N.beta-refl
    h2 : P.Typed Γ F.F7.p2
    h2 = P.apply-forward {f = F.F7.p1} {x = F.Q.Fdomain.code} wf h1 (T.hFdomain)
      (R.rounds-sound 32 (P.expand F.F7.p1)) (CD.beta-rounds 32 refl)
    h3 : P.Typed Γ F.F7.p3
    h3 = P.apply-forward {f = F.F7.p2} {x = F.C22.code} wf h2 (snd C22-typed)
      (R.rounds-sound 32 (P.expand F.F7.p2)) (CD.beta-rounds 32 refl)
    h4 : P.Typed Γ F.F7.p4
    h4 = P.apply-forward {f = F.F7.p3} {x = F.C7.code} wf h3 (snd C7-typed)
      (R.rounds-sound 32 (P.expand F.F7.p3)) (CD.beta-rounds 32 refl)
    h5 : P.Typed Γ F.F7.code
    h5 = P.apply-forward {f = F.F7.p4} {x = F.Q.Finner.code} wf h4 (T.hFinner)
      (R.rounds-sound 32 (P.expand F.F7.p4)) (CD.beta-rounds 32 refl)
  normal = family-normal (P.expand X) (P.expand A) (P.expand D) (P.expand E)
  classifier = family-sort (P.expand X) (P.expand A) (P.expand D) F.rank5
  normal-typed : N.Typ Γ normal classifier
  normal-typed = N.abstraction hX
    (N.abstraction (L.arrow-sorted
      (N.application (N.lookup-var (fsuc (fsuc (fsuc (fsuc fzero))))) (N.lookup-var fzero))
      (N.application (N.lookup-var (fsuc (fsuc (fsuc fzero)))) (N.lookup-var fzero)))
      (N.product
        (N.application (N.lookup-var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (N.lookup-var (fsuc fzero)))
        (N.application (N.application (N.lookup-var (fsuc (fsuc (fsuc (fsuc fzero))))) (N.lookup-var (fsuc (fsuc fzero))))
          (L.arrow-apply (N.lookup-var (fsuc fzero)) (N.lookup-var fzero)))))
  forward : R.Steps (P.expand F.code) normal
  forward = R.rounds-sound 32 (P.expand F.code)
  precisely-typed : N.Typ Γ (P.expand F.code) classifier
  precisely-typed = P.retype-forward {t = F.code} wf F7-typed normal-typed forward

module Family {n : Nat} (u a d e : Nat) (X A D E f : P.Code n) where
  module T = FamilyTemplate u a d e
  module Q = FamilyRecipe u a d e X A D E f
  code : P.Code n
  code = Q.code
  images : Fin 5 → P.Code n
  images i = R.caseFin i f (λ j → R.caseFin j E (λ k → R.caseFin k D
    (λ l → R.caseFin l A (λ m → R.caseFin m X (λ ())))))
  σ : Fin 5 → N.Term n
  σ i = P.expand (images i)
  classifier : N.Term n
  classifier = family-sort (P.expand X) (P.expand A) (P.expand D) Q.rank5
  typed : {Γ : N.Context n}
    → N.Typ Γ (P.expand X) (R.U u) → N.Typ Γ (P.expand A) (L.arrow (P.expand X) (R.U a))
    → N.Typ Γ (P.expand D) (L.arrow (P.expand X) (R.U d))
    → N.Typ Γ (P.expand E) (DVC.families (P.expand X) (P.expand D) e)
    → N.Typ Γ (P.expand f) (DVC.input (P.expand X) (P.expand D) (P.expand E))
    → N.Typ Γ (P.expand code) classifier
  typed {Γ} hX hA hD hE hf = subst (N.Typ Γ (P.expand code))
    (family-sort-replace σ (P.expand T.X) (P.expand T.A) (P.expand T.D) Q.rank5)
    (Action.typed images valid {t = T.F.code} T.precisely-typed)
    where
    valid : Sub.TypedSub T.Γ Γ σ
    valid i = A.fin-cases (λ i → N.Typ Γ (σ i) (R.replace σ (N.lookup T.Γ i))) i
      (subst (N.Typ Γ (P.expand f)) (sym (DVC.input-replace σ (P.expand T.X) (P.expand T.D) (P.expand T.E))) hf)
      (λ j → A.fin-cases (λ j → N.Typ Γ (σ (fsuc j)) (R.replace σ (N.lookup T.Γ (fsuc j)))) j
        (subst (N.Typ Γ (P.expand E)) (sym (DVC.families-replace σ (P.expand T.X) (P.expand T.D) e)) hE)
        (λ k → A.fin-cases (λ k → N.Typ Γ (σ (fsuc (fsuc k))) (R.replace σ (N.lookup T.Γ (fsuc (fsuc k))))) k
          (subst (N.Typ Γ (P.expand D)) (sym (L.arrow-replace σ (P.expand T.X) (R.U d))) hD)
          (λ l → A.fin-cases
            (λ l → N.Typ Γ (σ (fsuc (fsuc (fsuc l))))
              (R.replace σ (N.lookup T.Γ (fsuc (fsuc (fsuc l)))))) l
            (subst (N.Typ Γ (P.expand A)) (sym (L.arrow-replace σ (P.expand T.X) (R.U a))) hA)
            (λ m → A.fin-cases
              (λ m → N.Typ Γ (σ (fsuc (fsuc (fsuc (fsuc m)))))
                (R.replace σ (N.lookup T.Γ (fsuc (fsuc (fsuc (fsuc m))))))) m hX (λ ())))))
  normal = family-normal (P.expand X) (P.expand A) (P.expand D) (P.expand E)
  forward : R.Steps (P.expand code) normal
  forward = subst2 R.Steps (Action.expand-replace images T.F.code)
    (family-normal-replace σ (P.expand T.X) (P.expand T.A) (P.expand T.D) (P.expand T.E))
    (Action.steps σ T.forward)
