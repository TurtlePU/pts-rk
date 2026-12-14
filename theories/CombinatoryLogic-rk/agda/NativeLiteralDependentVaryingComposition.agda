{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralDependentVaryingComposition where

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

families : ∀ {n} → N.Term n → N.Term n → Nat → N.Term n
families X D e = R.pi X (R.pi (R.app (R.shift D) (R.var fzero)) (R.U e))
input : ∀ {n} → N.Term n → N.Term n → N.Term n → N.Term n
input X D E = R.pi X (Dep.family (R.app (R.shift D) (R.var fzero)) (R.app (R.shift E) (R.var fzero)))
input-sorted : ∀ {n u d e} {Γ : N.Context n} {X D E}
  → N.Typ Γ X (R.U u) → N.Typ Γ D (L.arrow X (R.U d)) → N.Typ Γ E (families X D e)
  → N.Typ Γ (input X D E) (R.U (max (suc u) (max (suc d) e)))
input-sorted {e = e} {Γ = Γ} {X = X} {D = D} {E = E} hX hD hE = N.product hX (Dep.family-sorted
  (L.arrow-apply (L.weaken-arrow hD) (N.lookup-var fzero))
  (subst (N.Typ (N.extend Γ X) (R.app (R.shift E) (R.var fzero)))
    (cong (λ z → R.pi (R.app z (R.var fzero)) (R.U e))
      (cong (λ z → R.substitute z (R.var fzero)) (A.rename-shift fsuc D)
        ∙ A.substitute-shift (R.shift D) (R.var fzero)))
    (N.application (Sub.weakening hE) (N.lookup-var fzero))))

families-replace : ∀ {m n} (σ : Fin m → N.Term n) X D e
  → R.replace σ (families X D e) ≡ families (R.replace σ X) (R.replace σ D) e
families-replace σ X D e = cong (λ z → R.pi (R.replace σ X) (R.pi (R.app z (R.var fzero)) (R.U e)))
  (A.replace-shift σ D)
input-replace : ∀ {m n} (σ : Fin m → N.Term n) X D E
  → R.replace σ (input X D E) ≡ input (R.replace σ X) (R.replace σ D) (R.replace σ E)
input-replace σ X D E = cong (R.pi (R.replace σ X))
  (Dep.family-replace (R.liftSubstitution σ) (R.app (R.shift D) (R.var fzero)) (R.app (R.shift E) (R.var fzero))
    ∙ cong₂ Dep.family (cong (λ z → R.app z (R.var fzero)) (A.replace-shift σ D))
      (cong (λ z → R.app z (R.var fzero)) (A.replace-shift σ E)))
output : ∀ {n} → N.Term n → N.Term n → N.Term n → N.Term n → N.Term n
output X A D E = R.pi X
  (R.pi (L.arrow (R.app (R.shift A) (R.var fzero)) (R.app (R.shift D) (R.var fzero)))
    (R.pi (R.app (R.shift (R.shift A)) (R.var (fsuc fzero)))
      (R.app (R.app (R.shift (R.shift (R.shift E))) (R.var (fsuc (fsuc fzero))))
        (R.app (R.var (fsuc fzero)) (R.var fzero)))))
output-replace : ∀ {m n} (σ : Fin m → N.Term n) X A D E
  → R.replace σ (output X A D E) ≡ output (R.replace σ X) (R.replace σ A) (R.replace σ D) (R.replace σ E)
output-replace σ X A D E = cong (R.pi (R.replace σ X))
  (cong₂ R.pi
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

module Recipe {n : Nat} (u a d e : Nat) (X A D E f : P.Code n) where
  rs = St.domain-ranks (Basis.S a d e)
  rank1 = St.suffix-rank rs e (fsuc fzero)
  rank2 = St.suffix-rank rs e (fsuc (fsuc fzero))
  rank3 = St.suffix-rank rs e (fsuc (fsuc (fsuc fzero)))
  rank4 = St.suffix-rank rs e (fsuc (fsuc (fsuc (fsuc fzero))))
  meta4-rank = St.suffix-rank (St.take-ranks rs (fsuc (fsuc (fsuc (fsuc fzero))))) zero (fsuc (fsuc fzero))
  meta3-rank = St.suffix-rank (St.take-ranks rs (fsuc (fsuc (fsuc (fsuc fzero))))) zero (fsuc (fsuc (fsuc fzero)))
  sort4-rank1 = St.suffix-rank (St.take-ranks rs (fsuc (fsuc (fsuc (fsuc fzero))))) zero (fsuc fzero)
  meta-rank = St.suffix-rank (St.take-ranks rs (fsuc (fsuc (fsuc fzero)))) zero (fsuc (fsuc fzero))
  sort-rank1 = St.suffix-rank (St.take-ranks rs (fsuc (fsuc (fsuc fzero)))) zero (fsuc fzero)
  rCD = max (suc a) (suc d)
  rDE = max (suc d) e
  rFD = max (suc a) rDE
  rAD = max (suc a) d
  rAE = max (suc a) e
  rResult = max (suc rAD) rAE
  module Lift1 = Dep.Instance u zero rank1 X (P.universe a)
    (P.atom (At.S3 a d e zero)) (P.atom (At.S1 a d e zero)) A
  module Lift4 = Dep.Instance u zero (suc (suc a)) X (P.universe a)
    (P.atom (At.P3 a d rank2)) (P.atom (At.S4 a d e zero)) A
  module Lift5 = Dep.Instance u zero sort-rank1 X (P.universe a)
    (P.atom (At.S10 a d e rank3)) (P.atom (At.S5 a d e zero)) A
  module Lift11 = Dep.Instance u zero (suc (suc a)) X (P.universe a)
    (P.atom (At.P3 a d meta-rank)) (P.atom (At.S11 a d e rank3)) A
  module Lift6 = Dep.Instance u zero sort4-rank1 X (P.universe a)
    (P.atom (At.S14 a d e rank4)) (P.atom (At.S6 a d e zero)) A
  module Lift15 = Dep.Instance u zero (suc (suc a)) X (P.universe a)
    (P.atom (At.P3 a d meta4-rank)) (P.atom (At.S15 a d e rank4)) A
  module Lift16 = Dep.Instance u zero sort-rank1 X (P.universe a)
    (P.atom (At.S10 a d e meta3-rank)) (P.atom (At.S16 a d e rank4)) A
  module Lift11b = Dep.Instance u zero (suc (suc a)) X (P.universe a)
    (P.atom (At.P3 a d meta-rank)) (P.atom (At.S11 a d e meta3-rank)) A
  module Bdomain = Comp.Instance.Applied u zero zero X (P.universe a)
    (P.universe (suc a)) (P.atom (At.I6 a d)) A
  module Binner = VF.Instance u a d X A D
  module Tdomain = Comp.Instance.Applied u zero zero X (P.universe d)
    (P.universe (suc d)) (P.atom (At.I6 d e)) D
  module Cinner = VV.Instance u a (suc d) X A Tdomain.program E
  module Cdomain = W.Binary u zero zero zero X (P.universe a) (P.universe (suc d))
    (P.universe rCD) (Arrow.Arrow.code a (suc d)) A Tdomain.program
  module ProductDE = PF.Instance u d e X D E
  module Finner = VV.Instance u a rDE X A ProductDE.code f
  module Fdomain = W.Binary u zero zero zero X (P.universe a) (P.universe rDE)
    (P.universe rFD) (Arrow.Arrow.code a rDE) A ProductDE.code
  module First where
    s : P.Code n
    s = P.atom (At.S1 u (suc a) rank2 zero)
    p1 = P.apply s X
    p2 = P.apply p1 Bdomain.program
    p3 = P.apply p2 Lift4.code
    p4 = P.apply p3 Lift1.code
    code = P.apply p4 Binner.code
  module Metadata where
    s : P.Code n
    s = P.atom (At.S1 u (suc a) meta-rank zero)
    p1 = P.apply s X
    p2 = P.apply p1 Bdomain.program
    p3 = P.apply p2 Lift11.code
    p4 = P.apply p3 Lift5.code
    code = P.apply p4 Binner.code
  module Second where
    s : P.Code n
    s = P.atom (At.S1 u rCD rank3 zero)
    p1 = P.apply s X
    p2 = P.apply p1 Cdomain.code
    p3 = P.apply p2 Metadata.code
    p4 = P.apply p3 First.code
    code = P.apply p4 Cinner.code
  module Metadata4 where
    s : P.Code n
    s = P.atom (At.S1 u (suc a) meta4-rank zero)
    p1 = P.apply s X
    p2 = P.apply p1 Bdomain.program
    p3 = P.apply p2 Lift15.code
    p4 = P.apply p3 Lift6.code
    code = P.apply p4 Binner.code
  module Metadata3 where
    s : P.Code n
    s = P.atom (At.S1 u (suc a) meta-rank zero)
    p1 = P.apply s X
    p2 = P.apply p1 Bdomain.program
    p3 = P.apply p2 Lift11b.code
    p4 = P.apply p3 Lift16.code
    code = P.apply p4 Binner.code
  module LastClassifier where
    s : P.Code n
    s = P.atom (At.S1 u rCD meta3-rank zero)
    p1 = P.apply s X
    p2 = P.apply p1 Cdomain.code
    p3 = P.apply p2 Metadata3.code
    p4 = P.apply p3 Metadata4.code
    code = P.apply p4 Cinner.code
  module Final where
    s : P.Code n
    s = P.atom (At.S1 u rFD rank4 zero)
    p1 = P.apply s X
    p2 = P.apply p1 Fdomain.code
    p3 = P.apply p2 LastClassifier.code
    p4 = P.apply p3 Second.code
    code = P.apply p4 Finner.code
  code = Final.code

module Template (u a d e : Nat) where
  private
    Γ₁ = N.extend N.empty (R.U u)
    Γ₂ = N.extend Γ₁ (L.arrow (R.var fzero) (R.U a))
    Γ₃ = N.extend Γ₂ (L.arrow (R.var (fsuc fzero)) (R.U d))
    Γ₄ = N.extend Γ₃ (families (R.var (fsuc (fsuc fzero))) (R.var fzero) e)
  Γ : N.Context 5
  Γ = N.extend Γ₄ (input (R.var (fsuc (fsuc (fsuc fzero)))) (R.var (fsuc fzero)) (R.var fzero))
  wf : N.WellFormed Γ
  wf = N.wf-extend (N.wf-extend (N.wf-extend (N.wf-extend (N.wf-extend N.wf-empty (N.universe u))
    (L.arrow-sorted (N.lookup-var fzero) (N.universe a)))
    (L.arrow-sorted (N.lookup-var (fsuc fzero)) (N.universe d)))
    (N.product (N.lookup-var (fsuc (fsuc fzero)))
      (N.product (N.application (N.lookup-var (fsuc fzero)) (N.lookup-var fzero)) (N.universe e))))
    (input-sorted (N.lookup-var (fsuc (fsuc (fsuc fzero)))) (N.lookup-var (fsuc fzero)) (N.lookup-var fzero))
  X A D E f : P.Code 5
  X = P.free (fsuc (fsuc (fsuc (fsuc fzero))))
  A = P.free (fsuc (fsuc (fsuc fzero)))
  D = P.free (fsuc (fsuc fzero))
  E = P.free (fsuc fzero)
  f = P.free fzero
  hX : N.Typ Γ (P.expand X) (R.U u)
  hX = N.lookup-var (fsuc (fsuc (fsuc (fsuc fzero))))
  hA : N.Typ Γ (P.expand A) (L.arrow (P.expand X) (R.U a))
  hA = N.lookup-var (fsuc (fsuc (fsuc fzero)))
  hD : N.Typ Γ (P.expand D) (L.arrow (P.expand X) (R.U d))
  hD = N.lookup-var (fsuc (fsuc fzero))
  hE : N.Typ Γ (P.expand E) (families (P.expand X) (P.expand D) e)
  hE = N.lookup-var (fsuc fzero)
  hf : N.Typ Γ (P.expand f) (input (P.expand X) (P.expand D) (P.expand E))
  hf = N.lookup-var fzero
  module Q = Recipe u a d e X A D E f
  hLift1 = Q.Lift1.typed hX (N.universe a) (At.scheme-typed Γ (At.S3 a d e zero))
    (N.conversion (At.scheme-typed Γ (At.S1 a d e zero))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.S3 a d e zero))) (CD.beta-rounds 4 refl)) hA
  hLift4 = Q.Lift4.typed hX (N.universe a) (At.scheme-typed Γ (At.P3 a d Q.rank2))
    (N.conversion (At.scheme-typed Γ (At.S4 a d e zero))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.P3 a d Q.rank2))) (CD.beta-rounds 4 refl)) hA
  hLift5 = Q.Lift5.typed hX (N.universe a) (At.scheme-typed Γ (At.S10 a d e Q.rank3))
    (N.conversion (At.scheme-typed Γ (At.S5 a d e zero))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.S10 a d e Q.rank3))) (CD.beta-rounds 4 refl)) hA
  hLift11 = Q.Lift11.typed hX (N.universe a) (At.scheme-typed Γ (At.P3 a d Q.meta-rank))
    (N.conversion (At.scheme-typed Γ (At.S11 a d e Q.rank3))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.P3 a d Q.meta-rank))) (CD.beta-rounds 4 refl)) hA
  hLift6 = Q.Lift6.typed hX (N.universe a) (At.scheme-typed Γ (At.S14 a d e Q.rank4))
    (N.conversion (At.scheme-typed Γ (At.S6 a d e zero))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.S14 a d e Q.rank4))) (CD.beta-rounds 4 refl)) hA
  hLift15 = Q.Lift15.typed hX (N.universe a) (At.scheme-typed Γ (At.P3 a d Q.meta4-rank))
    (N.conversion (At.scheme-typed Γ (At.S15 a d e Q.rank4))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.P3 a d Q.meta4-rank))) (CD.beta-rounds 4 refl)) hA
  hLift16 = Q.Lift16.typed hX (N.universe a) (At.scheme-typed Γ (At.S10 a d e Q.meta3-rank))
    (N.conversion (At.scheme-typed Γ (At.S16 a d e Q.rank4))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.S10 a d e Q.meta3-rank))) (CD.beta-rounds 4 refl)) hA
  hLift11b = Q.Lift11b.typed hX (N.universe a) (At.scheme-typed Γ (At.P3 a d Q.meta-rank))
    (N.conversion (At.scheme-typed Γ (At.S11 a d e Q.meta3-rank))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.P3 a d Q.meta-rank))) (CD.beta-rounds 4 refl)) hA
  hBdomain = Q.Bdomain.program-typed hX (N.universe a) (N.universe (suc a))
    (At.scheme-typed Γ (At.I6 a d)) hA
  hBinner = Q.Binner.typed hX hA hD
  hTdomain = Q.Tdomain.program-typed hX (N.universe d) (N.universe (suc d))
    (At.scheme-typed Γ (At.I6 d e)) hD
  hCinner = Q.Cinner.typed hX hA hTdomain (N.conversion hE
    (Dep.family-sorted hX hTdomain) (CD.beta-rounds 16 refl))
  hCdomain = Q.Cdomain.typed hX (N.universe a) (N.universe (suc d)) (N.universe Q.rCD)
    (Arrow.Arrow.typed a (suc d) Γ wf) hA hTdomain
  hProductDE = Q.ProductDE.typed hX hD hE
  hFinner = Q.Finner.typed hX hA hProductDE (N.conversion hf
    (Dep.family-sorted hX hProductDE) (CD.beta-rounds 16 refl))
  hFdomain = Q.Fdomain.typed hX (N.universe a) (N.universe Q.rDE) (N.universe Q.rFD)
    (Arrow.Arrow.typed a Q.rDE Γ wf) hA hProductDE
  first-typed : P.Typed Γ Q.First.code
  first-typed = h5
    where
    h0 : P.Typed Γ Q.First.s
    h0 = At.classifier (At.S1 u (suc a) (Q.rank2) zero) , At.scheme-typed Γ (At.S1 u (suc a) (Q.rank2) zero)
    h1 : P.Typed Γ Q.First.p1
    h1 = P.apply-forward {f = Q.First.s} {x = X} wf h0 (hX)
      R.done N.beta-refl
    h2 : P.Typed Γ Q.First.p2
    h2 = P.apply-forward {f = Q.First.p1} {x = Q.Bdomain.program} wf h1 (hBdomain)
      (R.rounds-sound 32 (P.expand Q.First.p1)) (CD.beta-rounds 32 refl)
    h3 : P.Typed Γ Q.First.p3
    h3 = P.apply-forward {f = Q.First.p2} {x = Q.Lift4.code} wf h2 (hLift4)
      (R.rounds-sound 32 (P.expand Q.First.p2)) (CD.beta-rounds 32 refl)
    h4 : P.Typed Γ Q.First.p4
    h4 = P.apply-forward {f = Q.First.p3} {x = Q.Lift1.code} wf h3 (hLift1)
      (R.rounds-sound 32 (P.expand Q.First.p3)) (CD.beta-rounds 32 refl)
    h5 : P.Typed Γ Q.First.code
    h5 = P.apply-forward {f = Q.First.p4} {x = Q.Binner.code} wf h4 (hBinner)
      (R.rounds-sound 32 (P.expand Q.First.p4)) (CD.beta-rounds 32 refl)
  metadata-typed : P.Typed Γ Q.Metadata.code
  metadata-typed = h5
    where
    h0 : P.Typed Γ Q.Metadata.s
    h0 = At.classifier (At.S1 u (suc a) (Q.meta-rank) zero) , At.scheme-typed Γ (At.S1 u (suc a) (Q.meta-rank) zero)
    h1 : P.Typed Γ Q.Metadata.p1
    h1 = P.apply-forward {f = Q.Metadata.s} {x = X} wf h0 (hX)
      R.done N.beta-refl
    h2 : P.Typed Γ Q.Metadata.p2
    h2 = P.apply-forward {f = Q.Metadata.p1} {x = Q.Bdomain.program} wf h1 (hBdomain)
      (R.rounds-sound 32 (P.expand Q.Metadata.p1)) (CD.beta-rounds 32 refl)
    h3 : P.Typed Γ Q.Metadata.p3
    h3 = P.apply-forward {f = Q.Metadata.p2} {x = Q.Lift11.code} wf h2 (hLift11)
      (R.rounds-sound 32 (P.expand Q.Metadata.p2)) (CD.beta-rounds 32 refl)
    h4 : P.Typed Γ Q.Metadata.p4
    h4 = P.apply-forward {f = Q.Metadata.p3} {x = Q.Lift5.code} wf h3 (hLift5)
      (R.rounds-sound 32 (P.expand Q.Metadata.p3)) (CD.beta-rounds 32 refl)
    h5 : P.Typed Γ Q.Metadata.code
    h5 = P.apply-forward {f = Q.Metadata.p4} {x = Q.Binner.code} wf h4 (hBinner)
      (R.rounds-sound 32 (P.expand Q.Metadata.p4)) (CD.beta-rounds 32 refl)
  second-typed : P.Typed Γ Q.Second.code
  second-typed = h5
    where
    h0 : P.Typed Γ Q.Second.s
    h0 = At.classifier (At.S1 u (Q.rCD) (Q.rank3) zero) , At.scheme-typed Γ (At.S1 u (Q.rCD) (Q.rank3) zero)
    h1 : P.Typed Γ Q.Second.p1
    h1 = P.apply-forward {f = Q.Second.s} {x = X} wf h0 (hX)
      R.done N.beta-refl
    h2 : P.Typed Γ Q.Second.p2
    h2 = P.apply-forward {f = Q.Second.p1} {x = Q.Cdomain.code} wf h1 (hCdomain)
      (R.rounds-sound 32 (P.expand Q.Second.p1)) (CD.beta-rounds 32 refl)
    h3 : P.Typed Γ Q.Second.p3
    h3 = P.apply-forward {f = Q.Second.p2} {x = Q.Metadata.code} wf h2 (snd metadata-typed)
      (R.rounds-sound 32 (P.expand Q.Second.p2)) (CD.beta-rounds 32 refl)
    h4 : P.Typed Γ Q.Second.p4
    h4 = P.apply-forward {f = Q.Second.p3} {x = Q.First.code} wf h3 (snd first-typed)
      (R.rounds-sound 32 (P.expand Q.Second.p3)) (CD.beta-rounds 32 refl)
    h5 : P.Typed Γ Q.Second.code
    h5 = P.apply-forward {f = Q.Second.p4} {x = Q.Cinner.code} wf h4 (hCinner)
      (R.rounds-sound 32 (P.expand Q.Second.p4)) (CD.beta-rounds 32 refl)
  metadata4-typed : P.Typed Γ Q.Metadata4.code
  metadata4-typed = h5
    where
    h0 : P.Typed Γ Q.Metadata4.s
    h0 = At.classifier (At.S1 u (suc a) (Q.meta4-rank) zero) , At.scheme-typed Γ (At.S1 u (suc a) (Q.meta4-rank) zero)
    h1 : P.Typed Γ Q.Metadata4.p1
    h1 = P.apply-forward {f = Q.Metadata4.s} {x = X} wf h0 (hX)
      R.done N.beta-refl
    h2 : P.Typed Γ Q.Metadata4.p2
    h2 = P.apply-forward {f = Q.Metadata4.p1} {x = Q.Bdomain.program} wf h1 (hBdomain)
      (R.rounds-sound 32 (P.expand Q.Metadata4.p1)) (CD.beta-rounds 32 refl)
    h3 : P.Typed Γ Q.Metadata4.p3
    h3 = P.apply-forward {f = Q.Metadata4.p2} {x = Q.Lift15.code} wf h2 (hLift15)
      (R.rounds-sound 32 (P.expand Q.Metadata4.p2)) (CD.beta-rounds 32 refl)
    h4 : P.Typed Γ Q.Metadata4.p4
    h4 = P.apply-forward {f = Q.Metadata4.p3} {x = Q.Lift6.code} wf h3 (hLift6)
      (R.rounds-sound 32 (P.expand Q.Metadata4.p3)) (CD.beta-rounds 32 refl)
    h5 : P.Typed Γ Q.Metadata4.code
    h5 = P.apply-forward {f = Q.Metadata4.p4} {x = Q.Binner.code} wf h4 (hBinner)
      (R.rounds-sound 32 (P.expand Q.Metadata4.p4)) (CD.beta-rounds 32 refl)
  metadata3-typed : P.Typed Γ Q.Metadata3.code
  metadata3-typed = h5
    where
    h0 : P.Typed Γ Q.Metadata3.s
    h0 = At.classifier (At.S1 u (suc a) (Q.meta-rank) zero) , At.scheme-typed Γ (At.S1 u (suc a) (Q.meta-rank) zero)
    h1 : P.Typed Γ Q.Metadata3.p1
    h1 = P.apply-forward {f = Q.Metadata3.s} {x = X} wf h0 (hX)
      R.done N.beta-refl
    h2 : P.Typed Γ Q.Metadata3.p2
    h2 = P.apply-forward {f = Q.Metadata3.p1} {x = Q.Bdomain.program} wf h1 (hBdomain)
      (R.rounds-sound 32 (P.expand Q.Metadata3.p1)) (CD.beta-rounds 32 refl)
    h3 : P.Typed Γ Q.Metadata3.p3
    h3 = P.apply-forward {f = Q.Metadata3.p2} {x = Q.Lift11b.code} wf h2 (hLift11b)
      (R.rounds-sound 32 (P.expand Q.Metadata3.p2)) (CD.beta-rounds 32 refl)
    h4 : P.Typed Γ Q.Metadata3.p4
    h4 = P.apply-forward {f = Q.Metadata3.p3} {x = Q.Lift16.code} wf h3 (hLift16)
      (R.rounds-sound 32 (P.expand Q.Metadata3.p3)) (CD.beta-rounds 32 refl)
    h5 : P.Typed Γ Q.Metadata3.code
    h5 = P.apply-forward {f = Q.Metadata3.p4} {x = Q.Binner.code} wf h4 (hBinner)
      (R.rounds-sound 32 (P.expand Q.Metadata3.p4)) (CD.beta-rounds 32 refl)
  last-classifier-typed : P.Typed Γ Q.LastClassifier.code
  last-classifier-typed = h5
    where
    h0 : P.Typed Γ Q.LastClassifier.s
    h0 = At.classifier (At.S1 u (Q.rCD) (Q.meta3-rank) zero) , At.scheme-typed Γ (At.S1 u (Q.rCD) (Q.meta3-rank) zero)
    h1 : P.Typed Γ Q.LastClassifier.p1
    h1 = P.apply-forward {f = Q.LastClassifier.s} {x = X} wf h0 (hX)
      R.done N.beta-refl
    h2 : P.Typed Γ Q.LastClassifier.p2
    h2 = P.apply-forward {f = Q.LastClassifier.p1} {x = Q.Cdomain.code} wf h1 (hCdomain)
      (R.rounds-sound 32 (P.expand Q.LastClassifier.p1)) (CD.beta-rounds 32 refl)
    h3 : P.Typed Γ Q.LastClassifier.p3
    h3 = P.apply-forward {f = Q.LastClassifier.p2} {x = Q.Metadata3.code} wf h2 (snd metadata3-typed)
      (R.rounds-sound 32 (P.expand Q.LastClassifier.p2)) (CD.beta-rounds 32 refl)
    h4 : P.Typed Γ Q.LastClassifier.p4
    h4 = P.apply-forward {f = Q.LastClassifier.p3} {x = Q.Metadata4.code} wf h3 (snd metadata4-typed)
      (R.rounds-sound 32 (P.expand Q.LastClassifier.p3)) (CD.beta-rounds 32 refl)
    h5 : P.Typed Γ Q.LastClassifier.code
    h5 = P.apply-forward {f = Q.LastClassifier.p4} {x = Q.Cinner.code} wf h4 (hCinner)
      (R.rounds-sound 32 (P.expand Q.LastClassifier.p4)) (CD.beta-rounds 32 refl)
  final-typed : P.Typed Γ Q.Final.code
  final-typed = h5
    where
    h0 : P.Typed Γ Q.Final.s
    h0 = At.classifier (At.S1 u (Q.rFD) (Q.rank4) zero) , At.scheme-typed Γ (At.S1 u (Q.rFD) (Q.rank4) zero)
    h1 : P.Typed Γ Q.Final.p1
    h1 = P.apply-forward {f = Q.Final.s} {x = X} wf h0 (hX)
      R.done N.beta-refl
    h2 : P.Typed Γ Q.Final.p2
    h2 = P.apply-forward {f = Q.Final.p1} {x = Q.Fdomain.code} wf h1 (hFdomain)
      (R.rounds-sound 32 (P.expand Q.Final.p1)) (CD.beta-rounds 32 refl)
    h3 : P.Typed Γ Q.Final.p3
    h3 = P.apply-forward {f = Q.Final.p2} {x = Q.LastClassifier.code} wf h2 (snd last-classifier-typed)
      (R.rounds-sound 32 (P.expand Q.Final.p2)) (CD.beta-rounds 32 refl)
    h4 : P.Typed Γ Q.Final.p4
    h4 = P.apply-forward {f = Q.Final.p3} {x = Q.Second.code} wf h3 (snd second-typed)
      (R.rounds-sound 32 (P.expand Q.Final.p3)) (CD.beta-rounds 32 refl)
    h5 : P.Typed Γ Q.Final.code
    h5 = P.apply-forward {f = Q.Final.p4} {x = Q.Finner.code} wf h4 (hFinner)
      (R.rounds-sound 32 (P.expand Q.Final.p4)) (CD.beta-rounds 32 refl)
  normal : N.Term 5
  normal = R.lam (P.expand X)
    (R.lam (L.arrow (R.app (R.var (fsuc (fsuc (fsuc (fsuc fzero))))) (R.var fzero))
      (R.app (R.var (fsuc (fsuc (fsuc fzero)))) (R.var fzero)))
      (R.lam (R.app (R.var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (R.var (fsuc fzero)))
        (R.app (R.app (R.var (fsuc (fsuc (fsuc fzero)))) (R.var (fsuc (fsuc fzero))))
          (R.app (R.var (fsuc fzero)) (R.var fzero)))))
  classifier : N.Term 5
  classifier = output (P.expand X) (P.expand A) (P.expand D) (P.expand E)
  normal-typed : N.Typ Γ normal classifier
  normal-typed = N.abstraction hX
    (N.abstraction (L.arrow-sorted
      (N.application (N.lookup-var (fsuc (fsuc (fsuc (fsuc fzero))))) (N.lookup-var fzero))
      (N.application (N.lookup-var (fsuc (fsuc (fsuc fzero)))) (N.lookup-var fzero)))
      (N.abstraction
        (N.application (N.lookup-var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (N.lookup-var (fsuc fzero)))
        (N.application (N.application (N.lookup-var (fsuc (fsuc (fsuc fzero)))) (N.lookup-var (fsuc (fsuc fzero))))
          (L.arrow-apply (N.lookup-var (fsuc fzero)) (N.lookup-var fzero)))))
  forward : R.Steps (P.expand Q.code) normal
  forward = R.rounds-sound 32 (P.expand Q.code)
  precisely-typed : N.Typ Γ (P.expand Q.code) classifier
  precisely-typed = P.retype-forward {t = Q.code} wf final-typed normal-typed forward

module Instance {n : Nat} (u a d e : Nat) (X A D E f : P.Code n) where
  module T = Template u a d e
  module Q = Recipe u a d e X A D E f
  code : P.Code n
  code = Q.code
  images : Fin 5 → P.Code n
  images i = R.caseFin i f (λ j → R.caseFin j E (λ k → R.caseFin k D
    (λ l → R.caseFin l A (λ m → R.caseFin m X (λ ())))))
  σ : Fin 5 → N.Term n
  σ i = P.expand (images i)
  classifier : N.Term n
  classifier = output (P.expand X) (P.expand A) (P.expand D) (P.expand E)
  typed : {Γ : N.Context n}
    → N.Typ Γ (P.expand X) (R.U u) → N.Typ Γ (P.expand A) (L.arrow (P.expand X) (R.U a))
    → N.Typ Γ (P.expand D) (L.arrow (P.expand X) (R.U d))
    → N.Typ Γ (P.expand E) (families (P.expand X) (P.expand D) e)
    → N.Typ Γ (P.expand f) (input (P.expand X) (P.expand D) (P.expand E))
    → N.Typ Γ (P.expand code) classifier
  typed {Γ} hX hA hD hE hf = subst (N.Typ Γ (P.expand code))
    (output-replace σ (P.expand T.X) (P.expand T.A) (P.expand T.D) (P.expand T.E))
    (Action.typed images valid {t = T.Q.code} T.precisely-typed)
    where
    valid : Sub.TypedSub T.Γ Γ σ
    valid i = A.fin-cases (λ i → N.Typ Γ (σ i) (R.replace σ (N.lookup T.Γ i))) i
      (subst (N.Typ Γ (P.expand f)) (sym (input-replace σ (P.expand T.X) (P.expand T.D) (P.expand T.E))) hf)
      (λ j → A.fin-cases (λ j → N.Typ Γ (σ (fsuc j)) (R.replace σ (N.lookup T.Γ (fsuc j)))) j
        (subst (N.Typ Γ (P.expand E)) (sym (families-replace σ (P.expand T.X) (P.expand T.D) e)) hE)
        (λ k → A.fin-cases (λ k → N.Typ Γ (σ (fsuc (fsuc k))) (R.replace σ (N.lookup T.Γ (fsuc (fsuc k))))) k
          (subst (N.Typ Γ (P.expand D)) (sym (L.arrow-replace σ (P.expand T.X) (R.U d))) hD)
          (λ l → A.fin-cases
            (λ l → N.Typ Γ (σ (fsuc (fsuc (fsuc l))))
              (R.replace σ (N.lookup T.Γ (fsuc (fsuc (fsuc l)))))) l
            (subst (N.Typ Γ (P.expand A)) (sym (L.arrow-replace σ (P.expand T.X) (R.U a))) hA)
            (λ m → A.fin-cases
              (λ m → N.Typ Γ (σ (fsuc (fsuc (fsuc (fsuc m)))))
                (R.replace σ (N.lookup T.Γ (fsuc (fsuc (fsuc (fsuc m))))))) m hX (λ ())))))
  normal : N.Term n
  normal = R.lam (P.expand X)
    (R.lam (L.arrow (R.app (R.shift (P.expand A)) (R.var fzero))
      (R.app (R.shift (P.expand D)) (R.var fzero)))
      (R.lam (R.app (R.shift (R.shift (P.expand A))) (R.var (fsuc fzero)))
        (R.app (R.app (R.shift (R.shift (R.shift (P.expand f)))) (R.var (fsuc (fsuc fzero))))
          (R.app (R.var (fsuc fzero)) (R.var fzero)))))
  forward : R.Steps (P.expand code) normal
  forward = subst2 R.Steps (Action.expand-replace images T.Q.code)
    (cong (R.lam (P.expand X))
      (cong (λ G → R.lam G
        (R.lam (R.app (R.shift (R.shift (P.expand A))) (R.var (fsuc fzero)))
          (R.app (R.app (R.shift (R.shift (R.shift (P.expand f)))) (R.var (fsuc (fsuc fzero))))
            (R.app (R.var (fsuc fzero)) (R.var fzero)))))
        (L.arrow-replace (R.liftSubstitution σ) (R.app (R.shift (P.expand T.A)) (R.var fzero))
          (R.app (R.shift (P.expand T.D)) (R.var fzero)))))
    (Action.steps σ T.forward)
