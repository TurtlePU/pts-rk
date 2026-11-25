{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryIntrinsicContextSource where

-- Every actual context path produces finite context equality. Source-only
-- context decomposition supplies all parent/rank/type paths; the ordinary
-- Readout is used only to serialize represented declaration equalities.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (J; substRefl)
import StrongCombinatory as Q
import AnnotatedCombinatorySource as A
import CombinatoryRealizedAlgebra as R
import CombinatoryContextView as View
import CombinatorySourceContextAlignment as Shape
import CombinatoryContextAlignment as Alignment
import CombinatoryIntrinsicCertificates as C
import CombinatoryIntrinsicEquality as E
import CombinatoryIntrinsicContextRelation as Relation
import CombinatoryIntrinsicEqualitySource as Equality
import CombinatoryIntrinsicSource as Source
import CombinatoryRealizationRawSoundness as Sound
import NativeTyping as N
private module S = A.CatalogueSource
private variable n m : Nat

cast-world : (p : n ≡ m) (Ω : S.Context n) → S.world (subst S.Context p Ω) ≡ S.world Ω
cast-world {n} p Ω = J (λ m p → S.world (subst S.Context p Ω) ≡ S.world Ω)
  (cong S.world (substRefl {B = S.Context} Ω)) p

module Interpret (readout : Sound.Readout)
  (extend-point : ∀ {n} (Ω : S.Context n) (r : Nat) (D : S.Code n) (v : Q.Tm (S.world Ω))
    (rd : S.Realizes Ω D v) (p : Q.tyOf v ≡ (zero , Q.U r))
    → Sound.Readout.context readout (S.extend Ω r D v rd p)
      ≡ N.extend (Sound.Readout.context readout Ω) (Sound.Readout.subject readout Ω v)) where
  private module Forward = Source.Interpret readout extend-point
  private module Equal = Equality.Interpret readout extend-point

  contexts : (Ω Ψ : S.Context n) → S.world Ω ≡ S.world Ψ
    → E.Context (Source.context Ω) (Source.context Ψ)
  contexts {zero} Ω Ψ p = transport
    (λ i → E.Context (Source.context (Shape.exact Ω i)) (Source.context (Shape.exact Ψ i))) E.empty
  contexts {suc n} Ω Ψ p =
    let left = Shape.data-of Ω
        right = Shape.data-of Ψ
        Γ = fst left
        Δ = fst right
        A = snd (snd (snd left))
        B = snd (snd (snd right))
        endpoint = cong S.world (Shape.exact Ω) ∙ p ∙ sym (cong S.world (Shape.exact Ψ))
        declarations = View.extension (R.decode A) (R.decode B) endpoint
        parent-path = cong fst declarations
        parents = contexts Γ Δ parent-path
        aligned = Shape.aligned Γ Δ parent-path
        moved = Alignment.type aligned A
        typed = Shape.ranked aligned A B declarations
        equal = E.Type.equal (Equal.types moved B typed)
        result = Relation.restore (Source.context (R.extend A)) (Source.context (R.extend B))
          (cong fst typed , Relation.view parents , Forward.type A , Forward.type B , equal)
    in transport (λ i → E.Context (Source.context (Shape.exact Ω i))
      (Source.context (Shape.exact Ψ i))) result

  scoped : (Ω : S.Context n) (Ψ : S.Context m) (p : S.world Ω ≡ S.world Ψ)
    → E.Context (Source.context (subst S.Context (Shape.length Ω Ψ p) Ω)) (Source.context Ψ)
  scoped Ω Ψ p = contexts (subst S.Context (Shape.length Ω Ψ p) Ω) Ψ
    (cast-world (Shape.length Ω Ψ p) Ω ∙ p)
