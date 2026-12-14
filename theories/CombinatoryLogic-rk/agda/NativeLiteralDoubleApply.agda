{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralDoubleApply where

-- A finite two-variable S expression. Classifier slots are explicit and
-- are eliminated by independently typed forward literal replacements.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueBasis as Basis
import CatalogueStages as St
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralProgramSubstitution as Action
import NativeLiteralConstantDomain as CD
import NativeLiteralComposition as Comp
import NativeLiteralDependentComposition as Dep
import NativeLiteralDependentApply as DA
import NativeTyping as N
import NativeAlgebra as A
import NativeLeibniz as L
import NativeSubstitution as Sub
import NativeInversion as Inv
import NativePreservation as Pres
import NativeConfluence as Conf
import BoundedReduction as R

private variable n : Nat
Typed : N.Context n → N.Term n → Set
Typed Γ t = Σ (N.Term _) (N.Typ Γ t)
apply-forward : {Γ : N.Context n} {f x D : N.Term n}
  {body : N.Term (suc n)} {X : N.Term n}
  → N.WellFormed Γ → Typed Γ f → N.Typ Γ x X
  → R.Steps f (R.lam D body) → N.Beta X D → Typed Γ (R.app f x)
apply-forward {Γ = Γ} {f} {x} {D} {body} wf (T , hf) hx forward equal
  with Inv.lam-inversion (Pres.subject-reductions wf hf forward)
... | a , B , hD , hbody , p = R.substitute B x , N.application
  (N.conversion hf (N.product hD (snd (Pres.type-correct (N.wf-extend wf hD) hbody)))
    (N.beta-sym p)) (N.conversion hx hD equal)

module Recipe {n : Nat} (u a b c : Nat) (X A B C f g Hc Hf Hg : P.Code n) where
  rs = St.domain-ranks (Basis.S a b c)
  rank1 = St.suffix-rank rs c (fsuc fzero)
  rank2 = St.suffix-rank rs c (fsuc (fsuc fzero))
  rank3 = St.suffix-rank rs c (fsuc (fsuc (fsuc fzero)))
  rank4 = St.suffix-rank rs c (fsuc (fsuc (fsuc (fsuc fzero))))
  meta4-rank = St.suffix-rank (St.take-ranks rs (fsuc (fsuc (fsuc (fsuc fzero))))) zero (fsuc (fsuc fzero))
  meta3-rank = St.suffix-rank (St.take-ranks rs (fsuc (fsuc (fsuc (fsuc fzero))))) zero (fsuc (fsuc (fsuc fzero)))
  sort4-rank1 = St.suffix-rank (St.take-ranks rs (fsuc (fsuc (fsuc (fsuc fzero))))) zero (fsuc fzero)
  meta-rank = St.suffix-rank (St.take-ranks rs (fsuc (fsuc (fsuc fzero)))) zero (fsuc (fsuc fzero))
  sort-rank1 = St.suffix-rank (St.take-ranks rs (fsuc (fsuc (fsuc fzero)))) zero (fsuc fzero)
  rCD = max (suc a) (suc b)
  rFD = max (suc a) (max (suc b) c)
  rGD = max (suc a) b
  module Lift1 = Dep.Instance u zero rank1 X (P.universe a)
    (P.atom (At.S3 a b c zero)) (P.atom (At.S1 a b c zero)) A
  module Lift4 = Dep.Instance u zero (suc (suc a)) X (P.universe a)
    (P.atom (At.P3 a b rank2)) (P.atom (At.S4 a b c zero)) A
  module Lift5 = Dep.Instance u zero sort-rank1 X (P.universe a)
    (P.atom (At.S10 a b c rank3)) (P.atom (At.S5 a b c zero)) A
  module Lift11 = Dep.Instance u zero (suc (suc a)) X (P.universe a)
    (P.atom (At.P3 a b meta-rank)) (P.atom (At.S11 a b c rank3)) A
  module Lift6 = Dep.Instance u zero sort4-rank1 X (P.universe a)
    (P.atom (At.S14 a b c rank4)) (P.atom (At.S6 a b c zero)) A
  module Lift15 = Dep.Instance u zero (suc (suc a)) X (P.universe a)
    (P.atom (At.P3 a b meta4-rank)) (P.atom (At.S15 a b c rank4)) A
  module Lift16 = Dep.Instance u zero sort-rank1 X (P.universe a)
    (P.atom (At.S10 a b c meta3-rank)) (P.atom (At.S16 a b c rank4)) A
  module Lift11b = Dep.Instance u zero (suc (suc a)) X (P.universe a)
    (P.atom (At.P3 a b meta-rank)) (P.atom (At.S11 a b c meta3-rank)) A
  module Bdomain = Comp.Instance.Applied u zero zero X (P.universe a)
    (P.universe (suc a)) (P.atom (At.I6 a b)) A
  module First where
    s : P.Code n
    s = P.atom (At.S1 u (suc a) rank2 zero)
    p1 = P.apply s X
    p2 = P.apply p1 Bdomain.program
    p3 = P.apply p2 Lift4.code
    p4 = P.apply p3 Lift1.code
    code = P.apply p4 B
  module Metadata where
    s : P.Code n
    s = P.atom (At.S1 u (suc a) meta-rank zero)
    p1 = P.apply s X
    p2 = P.apply p1 Bdomain.program
    p3 = P.apply p2 Lift11.code
    p4 = P.apply p3 Lift5.code
    code = P.apply p4 B
  module Second where
    s : P.Code n
    s = P.atom (At.S1 u rCD rank3 zero)
    p1 = P.apply s X
    p2 = P.apply p1 Hc
    p3 = P.apply p2 Metadata.code
    p4 = P.apply p3 First.code
    code = P.apply p4 C
  module Metadata4 where
    s : P.Code n
    s = P.atom (At.S1 u (suc a) meta4-rank zero)
    p1 = P.apply s X
    p2 = P.apply p1 Bdomain.program
    p3 = P.apply p2 Lift15.code
    p4 = P.apply p3 Lift6.code
    code = P.apply p4 B
  module Metadata3 where
    s : P.Code n
    s = P.atom (At.S1 u (suc a) meta-rank zero)
    p1 = P.apply s X
    p2 = P.apply p1 Bdomain.program
    p3 = P.apply p2 Lift11b.code
    p4 = P.apply p3 Lift16.code
    code = P.apply p4 B
  module LastClassifier where
    s : P.Code n
    s = P.atom (At.S1 u rCD meta3-rank zero)
    p1 = P.apply s X
    p2 = P.apply p1 Hc
    p3 = P.apply p2 Metadata3.code
    p4 = P.apply p3 Metadata4.code
    code = P.apply p4 C
  module Final where
    s : P.Code n
    s = P.atom (At.S1 u rFD rank4 zero)
    p1 = P.apply s X
    p2 = P.apply p1 Hf
    p3 = P.apply p2 LastClassifier.code
    p4 = P.apply p3 Second.code
    code = P.apply p4 f
  rank5 = St.suffix-rank rs c (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))
  m51 = St.suffix-rank (St.take-ranks rs (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) zero (fsuc (fzero))
  m52 = St.suffix-rank (St.take-ranks rs (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) zero (fsuc (fsuc (fzero)))
  m53 = St.suffix-rank (St.take-ranks rs (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) zero (fsuc (fsuc (fsuc (fzero))))
  m54 = St.suffix-rank (St.take-ranks rs (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) zero (fsuc (fsuc (fsuc (fsuc (fzero)))))
  module Lift7 = Dep.Instance u zero (m51) X (P.universe a)
    (P.atom (At.S19 a b c rank5)) (P.atom (At.S7 a b c zero)) A
  module Lift20 = Dep.Instance u zero (suc (suc a)) X (P.universe a)
    (P.atom (At.P3 a b m52)) (P.atom (At.S20 a b c rank5)) A
  module Lift21 = Dep.Instance u zero (sort-rank1) X (P.universe a)
    (P.atom (At.S10 a b c m53)) (P.atom (At.S21 a b c rank5)) A
  module Lift11c = Dep.Instance u zero (suc (suc a)) X (P.universe a)
    (P.atom (At.P3 a b meta-rank)) (P.atom (At.S11 a b c m53)) A
  module Lift22 = Dep.Instance u zero (sort4-rank1) X (P.universe a)
    (P.atom (At.S14 a b c m54)) (P.atom (At.S22 a b c rank5)) A
  module Lift15c = Dep.Instance u zero (suc (suc a)) X (P.universe a)
    (P.atom (At.P3 a b meta4-rank)) (P.atom (At.S15 a b c m54)) A
  module Lift16c = Dep.Instance u zero (sort-rank1) X (P.universe a)
    (P.atom (At.S10 a b c meta3-rank)) (P.atom (At.S16 a b c m54)) A
  module B7 where
    s : P.Code n
    s = P.atom (At.S1 u (suc a) (m52) zero)
    p1 = P.apply s X
    p2 = P.apply p1 Bdomain.program
    p3 = P.apply p2 Lift20.code
    p4 = P.apply p3 Lift7.code
    code = P.apply p4 B
  module B21 where
    s : P.Code n
    s = P.atom (At.S1 u (suc a) (meta-rank) zero)
    p1 = P.apply s X
    p2 = P.apply p1 Bdomain.program
    p3 = P.apply p2 Lift11c.code
    p4 = P.apply p3 Lift21.code
    code = P.apply p4 B
  module C7 where
    s : P.Code n
    s = P.atom (At.S1 u (rCD) (m53) zero)
    p1 = P.apply s X
    p2 = P.apply p1 Hc
    p3 = P.apply p2 B21.code
    p4 = P.apply p3 B7.code
    code = P.apply p4 C
  module B22 where
    s : P.Code n
    s = P.atom (At.S1 u (suc a) (meta4-rank) zero)
    p1 = P.apply s X
    p2 = P.apply p1 Bdomain.program
    p3 = P.apply p2 Lift15c.code
    p4 = P.apply p3 Lift22.code
    code = P.apply p4 B
  module B16 where
    s : P.Code n
    s = P.atom (At.S1 u (suc a) (meta-rank) zero)
    p1 = P.apply s X
    p2 = P.apply p1 Bdomain.program
    p3 = P.apply p2 Lift11b.code
    p4 = P.apply p3 Lift16c.code
    code = P.apply p4 B
  module C22 where
    s : P.Code n
    s = P.atom (At.S1 u (rCD) (meta3-rank) zero)
    p1 = P.apply s X
    p2 = P.apply p1 Hc
    p3 = P.apply p2 B16.code
    p4 = P.apply p3 B22.code
    code = P.apply p4 C
  module F7 where
    s : P.Code n
    s = P.atom (At.S1 u (rFD) (m54) zero)
    p1 = P.apply s X
    p2 = P.apply p1 Hf
    p3 = P.apply p2 C22.code
    p4 = P.apply p3 C7.code
    code = P.apply p4 f
  module Last where
    s : P.Code n
    s = P.atom (At.S1 u rGD rank5 zero)
    p1 = P.apply s X
    p2 = P.apply p1 Hg
    p3 = P.apply p2 F7.code
    p4 = P.apply p3 Final.code
    code = P.apply p4 g
  code = Last.code

module Template (u a b c : Nat) where
  Γ1 = N.extend N.empty (R.U u)
  Γ2 = N.extend Γ1 (L.arrow (R.var fzero) (R.U a))
  Γ3 = N.extend Γ2 (R.pi (R.var (fsuc fzero)) (L.arrow (R.app (R.var (fsuc fzero)) (R.var fzero)) (R.U b)))
  Γ4 = N.extend Γ3 (R.pi (R.var (fsuc (fsuc fzero))) (R.pi (R.app (R.var (fsuc (fsuc fzero))) (R.var fzero)) (R.pi (R.app (R.app (R.var (fsuc (fsuc fzero))) (R.var (fsuc fzero))) (R.var fzero)) (R.U c))))
  Γ5 = N.extend Γ4 (R.pi (R.var (fsuc (fsuc (fsuc fzero)))) (R.pi (R.app (R.var (fsuc (fsuc (fsuc fzero)))) (R.var fzero)) (R.pi (R.app (R.app (R.var (fsuc (fsuc (fsuc fzero)))) (R.var (fsuc fzero))) (R.var fzero)) (R.app (R.app (R.app (R.var (fsuc (fsuc (fsuc fzero)))) (R.var (fsuc (fsuc fzero)))) (R.var (fsuc fzero))) (R.var fzero)))))
  Γ6 = N.extend Γ5 (R.pi (R.var (fsuc (fsuc (fsuc (fsuc fzero))))) (R.pi (R.app (R.var (fsuc (fsuc (fsuc (fsuc fzero))))) (R.var fzero)) (R.app (R.app (R.var (fsuc (fsuc (fsuc (fsuc fzero))))) (R.var (fsuc fzero))) (R.var fzero))))
  Γ = Γ6
  wf : N.WellFormed Γ
  wf = N.wf-extend (N.wf-extend (N.wf-extend (N.wf-extend (N.wf-extend (N.wf-extend N.wf-empty (N.universe u))
    (L.arrow-sorted (N.lookup-var fzero) (N.universe a)))
    (N.product (N.lookup-var (fsuc fzero)) (L.arrow-sorted
      (N.application (N.lookup-var (fsuc fzero)) (N.lookup-var fzero)) (N.universe b))))
    (N.product (N.lookup-var (fsuc (fsuc fzero)))
      (N.product (N.application (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var fzero))
        (N.product (N.application (N.application (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var (fsuc fzero))) (N.lookup-var fzero)) (N.universe c)))))
    (N.product (N.lookup-var (fsuc (fsuc (fsuc fzero))))
      (N.product (N.application (N.lookup-var (fsuc (fsuc (fsuc fzero)))) (N.lookup-var fzero))
        (N.product (N.application (N.application (N.lookup-var (fsuc (fsuc (fsuc fzero)))) (N.lookup-var (fsuc fzero))) (N.lookup-var fzero))
          (N.application (N.application (N.application (N.lookup-var (fsuc (fsuc (fsuc fzero)))) (N.lookup-var (fsuc (fsuc fzero)))) (N.lookup-var (fsuc fzero))) (N.lookup-var fzero))))))
    (N.product (N.lookup-var (fsuc (fsuc (fsuc (fsuc fzero)))))
      (N.product (N.application (N.lookup-var (fsuc (fsuc (fsuc (fsuc fzero))))) (N.lookup-var fzero))
        (N.application (N.application (N.lookup-var (fsuc (fsuc (fsuc (fsuc fzero))))) (N.lookup-var (fsuc fzero))) (N.lookup-var fzero))))
  X : P.Code 6
  X = P.free (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
  A : P.Code 6
  A = P.free (fsuc (fsuc (fsuc (fsuc fzero))))
  B : P.Code 6
  B = P.free (fsuc (fsuc (fsuc fzero)))
  C : P.Code 6
  C = P.free (fsuc (fsuc fzero))
  f : P.Code 6
  f = P.free (fsuc fzero)
  g : P.Code 6
  g = P.free fzero
  hc-normal : N.Term 6
  hc-normal = (R.lam (R.var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (R.pi (R.app (R.var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (R.var fzero)) (R.pi (R.app (R.app (R.var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (R.var (fsuc fzero))) (R.var fzero)) (R.U c))))
  hf-normal : N.Term 6
  hf-normal = (R.lam (R.var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (R.pi (R.app (R.var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (R.var fzero)) (R.pi (R.app (R.app (R.var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (R.var (fsuc fzero))) (R.var fzero)) (R.app (R.app (R.app (R.var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (R.var (fsuc (fsuc fzero)))) (R.var (fsuc fzero))) (R.var fzero)))))
  hg-normal : N.Term 6
  hg-normal = (R.lam (R.var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (R.pi (R.app (R.var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (R.var fzero)) (R.app (R.app (R.var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (R.var (fsuc fzero))) (R.var fzero))))
  ρ : Fin 9 → N.Term 6
  ρ = (λ j → R.caseFin j (hg-normal) (λ j → R.caseFin j (hf-normal) (λ j → R.caseFin j (hc-normal) (λ j → R.caseFin j (P.expand g) (λ j → R.caseFin j (P.expand f) (λ j → R.caseFin j (P.expand C) (λ j → R.caseFin j (P.expand B) (λ j → R.caseFin j (P.expand A) (λ j → R.caseFin j (P.expand X) (λ ()))))))))))
  read : P.Code 9 → N.Term 6
  read t = R.replace ρ (P.expand t)
  module Q = Recipe {n = 9} u a b c (P.free (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (P.free (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (P.free (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (P.free (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (P.free (fsuc (fsuc (fsuc (fsuc fzero))))) (P.free (fsuc (fsuc (fsuc fzero)))) (P.free (fsuc (fsuc fzero))) (P.free (fsuc fzero)) (P.free fzero)
  module Native = Recipe u a b c X A B C f g (P.universe zero) (P.universe zero) (P.universe zero)
  hX = N.lookup-var {Γ = Γ} (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
  hA = N.lookup-var {Γ = Γ} (fsuc (fsuc (fsuc (fsuc fzero))))
  hB = N.lookup-var {Γ = Γ} (fsuc (fsuc (fsuc fzero)))
  hC = N.lookup-var {Γ = Γ} (fsuc (fsuc fzero))
  hf = N.lookup-var {Γ = Γ} (fsuc fzero)
  hg = N.lookup-var {Γ = Γ} fzero
  hHc = N.abstraction hX (N.product
    (N.application (N.lookup-var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (N.lookup-var fzero))
    (N.product (N.application (N.application (N.lookup-var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (N.lookup-var (fsuc fzero))) (N.lookup-var fzero)) (N.universe c)))
  hHf = N.abstraction hX (N.product
    (N.application (N.lookup-var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (N.lookup-var fzero))
    (N.product (N.application (N.application (N.lookup-var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (N.lookup-var (fsuc fzero))) (N.lookup-var fzero))
      (N.application (N.application (N.application (N.lookup-var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (N.lookup-var (fsuc (fsuc fzero)))) (N.lookup-var (fsuc fzero))) (N.lookup-var fzero))))
  hHg = N.abstraction hX (N.product
    (N.application (N.lookup-var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (N.lookup-var fzero))
    (N.application (N.application (N.lookup-var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (N.lookup-var (fsuc fzero))) (N.lookup-var fzero)))
  hLift1 = Native.Lift1.typed hX (N.universe a) (At.scheme-typed Γ (At.S3 a b c zero))
    (N.conversion (At.scheme-typed Γ (At.S1 a b c zero))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.S3 a b c zero))) (CD.beta-rounds 4 refl)) hA
  hLift4 = Native.Lift4.typed hX (N.universe a) (At.scheme-typed Γ (At.P3 a b Native.rank2))
    (N.conversion (At.scheme-typed Γ (At.S4 a b c zero))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.P3 a b Native.rank2))) (CD.beta-rounds 4 refl)) hA
  hLift5 = Native.Lift5.typed hX (N.universe a) (At.scheme-typed Γ (At.S10 a b c Native.rank3))
    (N.conversion (At.scheme-typed Γ (At.S5 a b c zero))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.S10 a b c Native.rank3))) (CD.beta-rounds 4 refl)) hA
  hLift11 = Native.Lift11.typed hX (N.universe a) (At.scheme-typed Γ (At.P3 a b Native.meta-rank))
    (N.conversion (At.scheme-typed Γ (At.S11 a b c Native.rank3))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.P3 a b Native.meta-rank))) (CD.beta-rounds 4 refl)) hA
  hLift6 = Native.Lift6.typed hX (N.universe a) (At.scheme-typed Γ (At.S14 a b c Native.rank4))
    (N.conversion (At.scheme-typed Γ (At.S6 a b c zero))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.S14 a b c Native.rank4))) (CD.beta-rounds 4 refl)) hA
  hLift15 = Native.Lift15.typed hX (N.universe a) (At.scheme-typed Γ (At.P3 a b Native.meta4-rank))
    (N.conversion (At.scheme-typed Γ (At.S15 a b c Native.rank4))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.P3 a b Native.meta4-rank))) (CD.beta-rounds 4 refl)) hA
  hLift16 = Native.Lift16.typed hX (N.universe a) (At.scheme-typed Γ (At.S10 a b c Native.meta3-rank))
    (N.conversion (At.scheme-typed Γ (At.S16 a b c Native.rank4))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.S10 a b c Native.meta3-rank))) (CD.beta-rounds 4 refl)) hA
  hLift11b = Native.Lift11b.typed hX (N.universe a) (At.scheme-typed Γ (At.P3 a b Native.meta-rank))
    (N.conversion (At.scheme-typed Γ (At.S11 a b c Native.meta3-rank))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.P3 a b Native.meta-rank))) (CD.beta-rounds 4 refl)) hA
  hBdomain = Native.Bdomain.program-typed hX (N.universe a) (N.universe (suc a))
    (At.scheme-typed Γ (At.I6 a b)) hA
  hLift7 = Native.Lift7.typed hX (N.universe a) (At.scheme-typed Γ (At.S19 a b c Native.rank5))
    (N.conversion (At.scheme-typed Γ (At.S7 a b c zero))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.S19 a b c Native.rank5))) (CD.beta-rounds 4 refl)) hA
  hLift20 = Native.Lift20.typed hX (N.universe a) (At.scheme-typed Γ (At.P3 a b Native.m52))
    (N.conversion (At.scheme-typed Γ (At.S20 a b c Native.rank5))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.P3 a b Native.m52))) (CD.beta-rounds 4 refl)) hA
  hLift21 = Native.Lift21.typed hX (N.universe a) (At.scheme-typed Γ (At.S10 a b c Native.m53))
    (N.conversion (At.scheme-typed Γ (At.S21 a b c Native.rank5))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.S10 a b c Native.m53))) (CD.beta-rounds 4 refl)) hA
  hLift11c = Native.Lift11c.typed hX (N.universe a) (At.scheme-typed Γ (At.P3 a b Native.meta-rank))
    (N.conversion (At.scheme-typed Γ (At.S11 a b c Native.m53))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.P3 a b Native.meta-rank))) (CD.beta-rounds 4 refl)) hA
  hLift22 = Native.Lift22.typed hX (N.universe a) (At.scheme-typed Γ (At.S14 a b c Native.m54))
    (N.conversion (At.scheme-typed Γ (At.S22 a b c Native.rank5))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.S14 a b c Native.m54))) (CD.beta-rounds 4 refl)) hA
  hLift15c = Native.Lift15c.typed hX (N.universe a) (At.scheme-typed Γ (At.P3 a b Native.meta4-rank))
    (N.conversion (At.scheme-typed Γ (At.S15 a b c Native.m54))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.P3 a b Native.meta4-rank))) (CD.beta-rounds 4 refl)) hA
  hLift16c = Native.Lift16c.typed hX (N.universe a) (At.scheme-typed Γ (At.S10 a b c Native.meta3-rank))
    (N.conversion (At.scheme-typed Γ (At.S16 a b c Native.m54))
      (Dep.family-sorted (N.universe a) (At.scheme-typed Γ (At.S10 a b c Native.meta3-rank))) (CD.beta-rounds 4 refl)) hA
  first-typed : Typed Γ (read Q.First.code)
  first-typed = h5
    where
    h0 : Typed Γ (read Q.First.s)
    h0 = At.classifier (At.S1 u (suc a) (Q.rank2) zero) , At.scheme-typed Γ (At.S1 u (suc a) (Q.rank2) zero)
    h1 : Typed Γ (read Q.First.p1)
    h1 = apply-forward wf h0 hX R.done N.beta-refl
    h2 : Typed Γ (read Q.First.p2)
    h2 = apply-forward wf h1 (hBdomain) (R.rounds-sound 24 (read Q.First.p1)) (CD.beta-rounds 24 refl)
    h3 : Typed Γ (read Q.First.p3)
    h3 = apply-forward wf h2 (hLift4) (R.rounds-sound 24 (read Q.First.p2)) (CD.beta-rounds 24 refl)
    h4 : Typed Γ (read Q.First.p4)
    h4 = apply-forward wf h3 (hLift1) (R.rounds-sound 24 (read Q.First.p3)) (CD.beta-rounds 24 refl)
    h5 : Typed Γ (read Q.First.code)
    h5 = apply-forward wf h4 (hB) (R.rounds-sound 24 (read Q.First.p4)) (CD.beta-rounds 24 refl)
  metadata-typed : Typed Γ (read Q.Metadata.code)
  metadata-typed = h5
    where
    h0 : Typed Γ (read Q.Metadata.s)
    h0 = At.classifier (At.S1 u (suc a) (Q.meta-rank) zero) , At.scheme-typed Γ (At.S1 u (suc a) (Q.meta-rank) zero)
    h1 : Typed Γ (read Q.Metadata.p1)
    h1 = apply-forward wf h0 hX R.done N.beta-refl
    h2 : Typed Γ (read Q.Metadata.p2)
    h2 = apply-forward wf h1 (hBdomain) (R.rounds-sound 24 (read Q.Metadata.p1)) (CD.beta-rounds 24 refl)
    h3 : Typed Γ (read Q.Metadata.p3)
    h3 = apply-forward wf h2 (hLift11) (R.rounds-sound 24 (read Q.Metadata.p2)) (CD.beta-rounds 24 refl)
    h4 : Typed Γ (read Q.Metadata.p4)
    h4 = apply-forward wf h3 (hLift5) (R.rounds-sound 24 (read Q.Metadata.p3)) (CD.beta-rounds 24 refl)
    h5 : Typed Γ (read Q.Metadata.code)
    h5 = apply-forward wf h4 (hB) (R.rounds-sound 24 (read Q.Metadata.p4)) (CD.beta-rounds 24 refl)
  second-typed : Typed Γ (read Q.Second.code)
  second-typed = h5
    where
    h0 : Typed Γ (read Q.Second.s)
    h0 = At.classifier (At.S1 u (Q.rCD) (Q.rank3) zero) , At.scheme-typed Γ (At.S1 u (Q.rCD) (Q.rank3) zero)
    h1 : Typed Γ (read Q.Second.p1)
    h1 = apply-forward wf h0 hX R.done N.beta-refl
    h2 : Typed Γ (read Q.Second.p2)
    h2 = apply-forward wf h1 (hHc) (R.rounds-sound 24 (read Q.Second.p1)) (CD.beta-rounds 24 refl)
    h3 : Typed Γ (read Q.Second.p3)
    h3 = apply-forward wf h2 (snd metadata-typed) (R.rounds-sound 24 (read Q.Second.p2)) (CD.beta-rounds 24 refl)
    h4 : Typed Γ (read Q.Second.p4)
    h4 = apply-forward wf h3 (snd first-typed) (R.rounds-sound 24 (read Q.Second.p3)) (CD.beta-rounds 24 refl)
    h5 : Typed Γ (read Q.Second.code)
    h5 = apply-forward wf h4 (hC) (R.rounds-sound 24 (read Q.Second.p4)) (CD.beta-rounds 24 refl)
  metadata4-typed : Typed Γ (read Q.Metadata4.code)
  metadata4-typed = h5
    where
    h0 : Typed Γ (read Q.Metadata4.s)
    h0 = At.classifier (At.S1 u (suc a) (Q.meta4-rank) zero) , At.scheme-typed Γ (At.S1 u (suc a) (Q.meta4-rank) zero)
    h1 : Typed Γ (read Q.Metadata4.p1)
    h1 = apply-forward wf h0 hX R.done N.beta-refl
    h2 : Typed Γ (read Q.Metadata4.p2)
    h2 = apply-forward wf h1 (hBdomain) (R.rounds-sound 24 (read Q.Metadata4.p1)) (CD.beta-rounds 24 refl)
    h3 : Typed Γ (read Q.Metadata4.p3)
    h3 = apply-forward wf h2 (hLift15) (R.rounds-sound 24 (read Q.Metadata4.p2)) (CD.beta-rounds 24 refl)
    h4 : Typed Γ (read Q.Metadata4.p4)
    h4 = apply-forward wf h3 (hLift6) (R.rounds-sound 24 (read Q.Metadata4.p3)) (CD.beta-rounds 24 refl)
    h5 : Typed Γ (read Q.Metadata4.code)
    h5 = apply-forward wf h4 (hB) (R.rounds-sound 24 (read Q.Metadata4.p4)) (CD.beta-rounds 24 refl)
  metadata3-typed : Typed Γ (read Q.Metadata3.code)
  metadata3-typed = h5
    where
    h0 : Typed Γ (read Q.Metadata3.s)
    h0 = At.classifier (At.S1 u (suc a) (Q.meta-rank) zero) , At.scheme-typed Γ (At.S1 u (suc a) (Q.meta-rank) zero)
    h1 : Typed Γ (read Q.Metadata3.p1)
    h1 = apply-forward wf h0 hX R.done N.beta-refl
    h2 : Typed Γ (read Q.Metadata3.p2)
    h2 = apply-forward wf h1 (hBdomain) (R.rounds-sound 24 (read Q.Metadata3.p1)) (CD.beta-rounds 24 refl)
    h3 : Typed Γ (read Q.Metadata3.p3)
    h3 = apply-forward wf h2 (hLift11b) (R.rounds-sound 24 (read Q.Metadata3.p2)) (CD.beta-rounds 24 refl)
    h4 : Typed Γ (read Q.Metadata3.p4)
    h4 = apply-forward wf h3 (hLift16) (R.rounds-sound 24 (read Q.Metadata3.p3)) (CD.beta-rounds 24 refl)
    h5 : Typed Γ (read Q.Metadata3.code)
    h5 = apply-forward wf h4 (hB) (R.rounds-sound 24 (read Q.Metadata3.p4)) (CD.beta-rounds 24 refl)
  lastclassifier-typed : Typed Γ (read Q.LastClassifier.code)
  lastclassifier-typed = h5
    where
    h0 : Typed Γ (read Q.LastClassifier.s)
    h0 = At.classifier (At.S1 u (Q.rCD) (Q.meta3-rank) zero) , At.scheme-typed Γ (At.S1 u (Q.rCD) (Q.meta3-rank) zero)
    h1 : Typed Γ (read Q.LastClassifier.p1)
    h1 = apply-forward wf h0 hX R.done N.beta-refl
    h2 : Typed Γ (read Q.LastClassifier.p2)
    h2 = apply-forward wf h1 (hHc) (R.rounds-sound 24 (read Q.LastClassifier.p1)) (CD.beta-rounds 24 refl)
    h3 : Typed Γ (read Q.LastClassifier.p3)
    h3 = apply-forward wf h2 (snd metadata3-typed) (R.rounds-sound 24 (read Q.LastClassifier.p2)) (CD.beta-rounds 24 refl)
    h4 : Typed Γ (read Q.LastClassifier.p4)
    h4 = apply-forward wf h3 (snd metadata4-typed) (R.rounds-sound 24 (read Q.LastClassifier.p3)) (CD.beta-rounds 24 refl)
    h5 : Typed Γ (read Q.LastClassifier.code)
    h5 = apply-forward wf h4 (hC) (R.rounds-sound 24 (read Q.LastClassifier.p4)) (CD.beta-rounds 24 refl)
  final-typed : Typed Γ (read Q.Final.code)
  final-typed = h5
    where
    h0 : Typed Γ (read Q.Final.s)
    h0 = At.classifier (At.S1 u (Q.rFD) (Q.rank4) zero) , At.scheme-typed Γ (At.S1 u (Q.rFD) (Q.rank4) zero)
    h1 : Typed Γ (read Q.Final.p1)
    h1 = apply-forward wf h0 hX R.done N.beta-refl
    h2 : Typed Γ (read Q.Final.p2)
    h2 = apply-forward wf h1 (hHf) (R.rounds-sound 24 (read Q.Final.p1)) (CD.beta-rounds 24 refl)
    h3 : Typed Γ (read Q.Final.p3)
    h3 = apply-forward wf h2 (snd lastclassifier-typed) (R.rounds-sound 24 (read Q.Final.p2)) (CD.beta-rounds 24 refl)
    h4 : Typed Γ (read Q.Final.p4)
    h4 = apply-forward wf h3 (snd second-typed) (R.rounds-sound 24 (read Q.Final.p3)) (CD.beta-rounds 24 refl)
    h5 : Typed Γ (read Q.Final.code)
    h5 = apply-forward wf h4 (hf) (R.rounds-sound 24 (read Q.Final.p4)) (CD.beta-rounds 24 refl)
  b7-typed : Typed Γ (read Q.B7.code)
  b7-typed = h5
    where
    h0 : Typed Γ (read Q.B7.s)
    h0 = At.classifier (At.S1 u (suc a) (Q.m52) zero) , At.scheme-typed Γ (At.S1 u (suc a) (Q.m52) zero)
    h1 : Typed Γ (read Q.B7.p1)
    h1 = apply-forward wf h0 hX R.done N.beta-refl
    h2 : Typed Γ (read Q.B7.p2)
    h2 = apply-forward wf h1 (hBdomain) (R.rounds-sound 24 (read Q.B7.p1)) (CD.beta-rounds 24 refl)
    h3 : Typed Γ (read Q.B7.p3)
    h3 = apply-forward wf h2 (hLift20) (R.rounds-sound 24 (read Q.B7.p2)) (CD.beta-rounds 24 refl)
    h4 : Typed Γ (read Q.B7.p4)
    h4 = apply-forward wf h3 (hLift7) (R.rounds-sound 24 (read Q.B7.p3)) (CD.beta-rounds 24 refl)
    h5 : Typed Γ (read Q.B7.code)
    h5 = apply-forward wf h4 (hB) (R.rounds-sound 24 (read Q.B7.p4)) (CD.beta-rounds 24 refl)
  b21-typed : Typed Γ (read Q.B21.code)
  b21-typed = h5
    where
    h0 : Typed Γ (read Q.B21.s)
    h0 = At.classifier (At.S1 u (suc a) (Q.meta-rank) zero) , At.scheme-typed Γ (At.S1 u (suc a) (Q.meta-rank) zero)
    h1 : Typed Γ (read Q.B21.p1)
    h1 = apply-forward wf h0 hX R.done N.beta-refl
    h2 : Typed Γ (read Q.B21.p2)
    h2 = apply-forward wf h1 (hBdomain) (R.rounds-sound 24 (read Q.B21.p1)) (CD.beta-rounds 24 refl)
    h3 : Typed Γ (read Q.B21.p3)
    h3 = apply-forward wf h2 (hLift11c) (R.rounds-sound 24 (read Q.B21.p2)) (CD.beta-rounds 24 refl)
    h4 : Typed Γ (read Q.B21.p4)
    h4 = apply-forward wf h3 (hLift21) (R.rounds-sound 24 (read Q.B21.p3)) (CD.beta-rounds 24 refl)
    h5 : Typed Γ (read Q.B21.code)
    h5 = apply-forward wf h4 (hB) (R.rounds-sound 24 (read Q.B21.p4)) (CD.beta-rounds 24 refl)
  c7-typed : Typed Γ (read Q.C7.code)
  c7-typed = h5
    where
    h0 : Typed Γ (read Q.C7.s)
    h0 = At.classifier (At.S1 u (Q.rCD) (Q.m53) zero) , At.scheme-typed Γ (At.S1 u (Q.rCD) (Q.m53) zero)
    h1 : Typed Γ (read Q.C7.p1)
    h1 = apply-forward wf h0 hX R.done N.beta-refl
    h2 : Typed Γ (read Q.C7.p2)
    h2 = apply-forward wf h1 (hHc) (R.rounds-sound 24 (read Q.C7.p1)) (CD.beta-rounds 24 refl)
    h3 : Typed Γ (read Q.C7.p3)
    h3 = apply-forward wf h2 (snd b21-typed) (R.rounds-sound 24 (read Q.C7.p2)) (CD.beta-rounds 24 refl)
    h4 : Typed Γ (read Q.C7.p4)
    h4 = apply-forward wf h3 (snd b7-typed) (R.rounds-sound 24 (read Q.C7.p3)) (CD.beta-rounds 24 refl)
    h5 : Typed Γ (read Q.C7.code)
    h5 = apply-forward wf h4 (hC) (R.rounds-sound 24 (read Q.C7.p4)) (CD.beta-rounds 24 refl)
  b22-typed : Typed Γ (read Q.B22.code)
  b22-typed = h5
    where
    h0 : Typed Γ (read Q.B22.s)
    h0 = At.classifier (At.S1 u (suc a) (Q.meta4-rank) zero) , At.scheme-typed Γ (At.S1 u (suc a) (Q.meta4-rank) zero)
    h1 : Typed Γ (read Q.B22.p1)
    h1 = apply-forward wf h0 hX R.done N.beta-refl
    h2 : Typed Γ (read Q.B22.p2)
    h2 = apply-forward wf h1 (hBdomain) (R.rounds-sound 24 (read Q.B22.p1)) (CD.beta-rounds 24 refl)
    h3 : Typed Γ (read Q.B22.p3)
    h3 = apply-forward wf h2 (hLift15c) (R.rounds-sound 24 (read Q.B22.p2)) (CD.beta-rounds 24 refl)
    h4 : Typed Γ (read Q.B22.p4)
    h4 = apply-forward wf h3 (hLift22) (R.rounds-sound 24 (read Q.B22.p3)) (CD.beta-rounds 24 refl)
    h5 : Typed Γ (read Q.B22.code)
    h5 = apply-forward wf h4 (hB) (R.rounds-sound 24 (read Q.B22.p4)) (CD.beta-rounds 24 refl)
  b16-typed : Typed Γ (read Q.B16.code)
  b16-typed = h5
    where
    h0 : Typed Γ (read Q.B16.s)
    h0 = At.classifier (At.S1 u (suc a) (Q.meta-rank) zero) , At.scheme-typed Γ (At.S1 u (suc a) (Q.meta-rank) zero)
    h1 : Typed Γ (read Q.B16.p1)
    h1 = apply-forward wf h0 hX R.done N.beta-refl
    h2 : Typed Γ (read Q.B16.p2)
    h2 = apply-forward wf h1 (hBdomain) (R.rounds-sound 24 (read Q.B16.p1)) (CD.beta-rounds 24 refl)
    h3 : Typed Γ (read Q.B16.p3)
    h3 = apply-forward wf h2 (hLift11b) (R.rounds-sound 24 (read Q.B16.p2)) (CD.beta-rounds 24 refl)
    h4 : Typed Γ (read Q.B16.p4)
    h4 = apply-forward wf h3 (hLift16c) (R.rounds-sound 24 (read Q.B16.p3)) (CD.beta-rounds 24 refl)
    h5 : Typed Γ (read Q.B16.code)
    h5 = apply-forward wf h4 (hB) (R.rounds-sound 24 (read Q.B16.p4)) (CD.beta-rounds 24 refl)
  c22-typed : Typed Γ (read Q.C22.code)
  c22-typed = h5
    where
    h0 : Typed Γ (read Q.C22.s)
    h0 = At.classifier (At.S1 u (Q.rCD) (Q.meta3-rank) zero) , At.scheme-typed Γ (At.S1 u (Q.rCD) (Q.meta3-rank) zero)
    h1 : Typed Γ (read Q.C22.p1)
    h1 = apply-forward wf h0 hX R.done N.beta-refl
    h2 : Typed Γ (read Q.C22.p2)
    h2 = apply-forward wf h1 (hHc) (R.rounds-sound 24 (read Q.C22.p1)) (CD.beta-rounds 24 refl)
    h3 : Typed Γ (read Q.C22.p3)
    h3 = apply-forward wf h2 (snd b16-typed) (R.rounds-sound 24 (read Q.C22.p2)) (CD.beta-rounds 24 refl)
    h4 : Typed Γ (read Q.C22.p4)
    h4 = apply-forward wf h3 (snd b22-typed) (R.rounds-sound 24 (read Q.C22.p3)) (CD.beta-rounds 24 refl)
    h5 : Typed Γ (read Q.C22.code)
    h5 = apply-forward wf h4 (hC) (R.rounds-sound 24 (read Q.C22.p4)) (CD.beta-rounds 24 refl)
  f7-typed : Typed Γ (read Q.F7.code)
  f7-typed = h5
    where
    h0 : Typed Γ (read Q.F7.s)
    h0 = At.classifier (At.S1 u (Q.rFD) (Q.m54) zero) , At.scheme-typed Γ (At.S1 u (Q.rFD) (Q.m54) zero)
    h1 : Typed Γ (read Q.F7.p1)
    h1 = apply-forward wf h0 hX R.done N.beta-refl
    h2 : Typed Γ (read Q.F7.p2)
    h2 = apply-forward wf h1 (hHf) (R.rounds-sound 24 (read Q.F7.p1)) (CD.beta-rounds 24 refl)
    h3 : Typed Γ (read Q.F7.p3)
    h3 = apply-forward wf h2 (snd c22-typed) (R.rounds-sound 24 (read Q.F7.p2)) (CD.beta-rounds 24 refl)
    h4 : Typed Γ (read Q.F7.p4)
    h4 = apply-forward wf h3 (snd c7-typed) (R.rounds-sound 24 (read Q.F7.p3)) (CD.beta-rounds 24 refl)
    h5 : Typed Γ (read Q.F7.code)
    h5 = apply-forward wf h4 (hf) (R.rounds-sound 24 (read Q.F7.p4)) (CD.beta-rounds 24 refl)
  last-typed : Typed Γ (read Q.Last.code)
  last-typed = h5
    where
    h0 : Typed Γ (read Q.Last.s)
    h0 = At.classifier (At.S1 u (Q.rGD) (Q.rank5) zero) , At.scheme-typed Γ (At.S1 u (Q.rGD) (Q.rank5) zero)
    h1 : Typed Γ (read Q.Last.p1)
    h1 = apply-forward wf h0 hX R.done N.beta-refl
    h2 : Typed Γ (read Q.Last.p2)
    h2 = apply-forward wf h1 (hHg) (R.rounds-sound 24 (read Q.Last.p1)) (CD.beta-rounds 24 refl)
    h3 : Typed Γ (read Q.Last.p3)
    h3 = apply-forward wf h2 (snd f7-typed) (R.rounds-sound 24 (read Q.Last.p2)) (CD.beta-rounds 24 refl)
    h4 : Typed Γ (read Q.Last.p4)
    h4 = apply-forward wf h3 (snd final-typed) (R.rounds-sound 24 (read Q.Last.p3)) (CD.beta-rounds 24 refl)
    h5 : Typed Γ (read Q.Last.code)
    h5 = apply-forward wf h4 (hg) (R.rounds-sound 24 (read Q.Last.p4)) (CD.beta-rounds 24 refl)
  normal : N.Term 6
  normal = (R.lam (R.var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (R.lam (R.app (R.var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (R.var fzero)) (R.app (R.app (R.app (R.var (fsuc (fsuc (fsuc fzero)))) (R.var (fsuc fzero))) (R.var fzero)) (R.app (R.app (R.var (fsuc (fsuc fzero))) (R.var (fsuc fzero))) (R.var fzero)))))
  classifier : N.Term 6
  classifier = (R.pi (R.var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (R.pi (R.app (R.var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (R.var fzero)) (R.app (R.app (R.app (R.var (fsuc (fsuc (fsuc (fsuc fzero))))) (R.var (fsuc fzero))) (R.var fzero)) (R.app (R.app (R.var (fsuc (fsuc fzero))) (R.var (fsuc fzero))) (R.var fzero)))))
  normal-typed : N.Typ Γ normal classifier
  normal-typed = N.abstraction hX (N.abstraction (N.application (N.lookup-var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (N.lookup-var fzero)) (N.application (N.application (N.application (N.lookup-var (fsuc (fsuc (fsuc fzero)))) (N.lookup-var (fsuc fzero))) (N.lookup-var fzero)) (N.application (N.application (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var (fsuc fzero))) (N.lookup-var fzero))))
  forward : R.Steps (read Q.code) normal
  forward = R.rounds-sound 32 (read Q.code)
  typed : N.Typ Γ (read Q.code) classifier
  typed = N.conversion (snd last-typed) (snd (Pres.type-correct wf normal-typed))
    (Pres.type-stability wf (snd last-typed) normal-typed (Conf.steps-beta forward))

import NativeLiteralSlotReplacement as Slots

-- Closing the six inputs uses original typed substitution. The three extra
-- slots are genuine classifier programs, with independent typing and exact
-- forward expansion to the displayed lambda templates above.
module Close (u a b c : Nat) (σ : Fin 6 → N.Term zero)
  (valid : Sub.TypedSub (Template.Γ u a b c) N.empty σ)
  (θ : Fin 9 → P.Code zero)
  (typed-slots : (i : Fin 9) → P.Typed N.empty (θ i))
  (forward-slots : (i : Fin 9) → R.Steps (P.expand (θ i))
    (R.replace σ (Template.ρ u a b c i))) where
  module T = Template u a b c
  module S = Slots.Apply (λ i → R.replace σ (T.ρ i)) θ typed-slots forward-slots
  code : P.Code zero
  code = Action.replace θ T.Q.code
  classifier : N.Term zero
  classifier = R.replace σ T.classifier
  normal : N.Term zero
  normal = R.replace σ T.normal
  typed : N.Typ N.empty (P.expand code) classifier
  typed = S.typing T.Q.code
    (subst (λ t → N.Typ N.empty t classifier)
      (A.replace-compose T.ρ σ (P.expand T.Q.code))
      (Sub.typed-replace valid T.typed))
  forward : R.Steps (P.expand code) normal
  forward = R.steps-trans (S.forward T.Q.code)
    (subst (λ t → R.Steps t normal)
      (A.replace-compose T.ρ σ (P.expand T.Q.code))
      (Action.steps σ T.forward))

-- These three annotation slots occur only in arguments eliminated by the
-- finite S computation. Runtime forward beta therefore does not require
-- expansion of the classifier programs.
module Runtime (u a b c : Nat) where
  module T = Template u a b c
  include : Fin 6 → Fin 9
  include i = fsuc (fsuc (fsuc i))
  normal : N.Term 9
  normal = R.rename include T.normal
  forward : R.Steps (P.expand T.Q.code) normal
  forward = R.rounds-sound 32 (P.expand T.Q.code)

import NativeLiteralSlotConversion as ConvertedSlots
import NormalizedSubstitution as Reduction

-- Classifier programs need only conversion to their template indices. Their
-- values disappear in Runtime.forward; six real data inputs retain actual
-- forward paths, including all lambda annotations of the result.
module CloseConverted (u a b c : Nat) (σ : Fin 6 → N.Term zero)
  (valid : Sub.TypedSub (Template.Γ u a b c) N.empty σ)
  (θ : Fin 9 → P.Code zero)
  (typed-slots : (i : Fin 9) → P.Typed N.empty (θ i))
  (beta-slots : (i : Fin 9) → N.Beta (P.expand (θ i))
    (R.replace σ (Template.ρ u a b c i)))
  (forward-inputs : (i : Fin 6) → R.Steps
    (P.expand (θ (Runtime.include u a b c i))) (σ i)) where
  module T = Template u a b c
  module Run = Runtime u a b c
  module S = ConvertedSlots.ApplyBeta (λ i → R.replace σ (T.ρ i)) θ typed-slots beta-slots
  code : P.Code zero
  code = Action.replace θ T.Q.code
  classifier : N.Term zero
  classifier = R.replace σ T.classifier
  normal : N.Term zero
  normal = R.replace σ T.normal
  typed : N.Typ N.empty (P.expand code) classifier
  typed = S.typing T.Q.code
    (subst (λ t → N.Typ N.empty t classifier)
      (A.replace-compose T.ρ σ (P.expand T.Q.code))
      (Sub.typed-replace valid T.typed))
  forward : R.Steps (P.expand code) normal
  forward = R.steps-trans
    (subst2 R.Steps (Action.expand-replace θ T.Q.code)
      (A.replace-rename Run.include (λ i → P.expand (θ i)) T.normal)
      (Action.steps (λ i → P.expand (θ i)) Run.forward))
    (Reduction.replace-image-steps forward-inputs T.normal)
