{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryIntrinsicEqualitySource where

-- Actual source paths produce independent typed equality certificates.
-- Substitution equality covers every component of a genuine source arrow;
-- the selected finite image codes may differ at every position.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import StrongCombinatory as Q
import AnnotatedCombinatorySource as A
import CombinatoryRealizedAlgebra as R
import CombinatoryQuotientTypeCodes as Codes
import CombinatoryIntrinsicCertificates as C
import CombinatoryIntrinsicCertificatesNative as CN
import CombinatoryIntrinsicEquality as E
import CombinatoryExpansionTyping as Expansion
import CombinatoryExpansionTypingNative as EN
import CombinatoryIntrinsicSource as Source
import CombinatoryIntrinsicSourceSubstitution as SourceSub
import CombinatoryRealizationRawSoundness as Sound
import NativeTyping as N
import NativeInversion as Inversion
private module S = A.CatalogueSource
private variable n m : Nat

module Interpret (readout : Sound.Readout)
  (extend-point : ∀ {n} (Ω : S.Context n) (r : Nat) (D : S.Code n) (v : Q.Tm (S.world Ω))
    (rd : S.Realizes Ω D v) (p : Q.tyOf v ≡ (zero , Q.U r))
    → Sound.Readout.context readout (S.extend Ω r D v rd p)
      ≡ N.extend (Sound.Readout.context readout Ω) (Sound.Readout.subject readout Ω v)) where
  private module I = Sound.Readout readout
  private module Raw = Sound.Interpret readout
  private module Forward = Source.Interpret readout extend-point
  private module Sub = SourceSub.Interpret readout extend-point

  equality : {Ω : S.Context n} {t u : S.Code n} {v w : Q.Tm (S.world Ω)}
    → S.Realizes Ω t v → S.Realizes Ω u w → v ≡ w
    → Expansion.Equal (C.expand t) (C.expand u)
  equality {Ω = Ω} {t} {u} rt ru p = EN.quote-equality
    (N.beta-trans (Inversion.beta-path (CN.expand-agrees t))
      (N.beta-trans (Raw.Result.agrees (Raw.realize rt))
        (N.beta-trans (Inversion.beta-path (cong (I.subject Ω) p))
          (N.beta-trans (N.beta-sym (Raw.Result.agrees (Raw.realize ru)))
            (Inversion.beta-path (sym (CN.expand-agrees u)))))))

  types : {Ω : S.Context n} {a b : Nat} {D F : S.Code n}
    (A : R.Type Ω a D) (B : R.Type Ω b F)
    → (a , R.decode A) ≡ (b , R.decode B)
    → E.Type (Source.context Ω) a D b F
  types A B p = E.type (Forward.type A) (Forward.type B)
    (equality (R.Type.realizes A) (R.Type.realizes B)
      (sym (Codes.code-decoded (R.Type.value A) (R.Type.sorted A))
        ∙ cong (λ ranked → Codes.code (snd ranked)) p
        ∙ Codes.code-decoded (R.Type.value B) (R.Type.sorted B)))

  terms : {Ω : S.Context n} {a b : Nat} {D F t u : S.Code n}
    {A : R.Type Ω a D} {B : R.Type Ω b F} (v : R.Term A t) (w : R.Term B u)
    → R.Term.value v ≡ R.Term.value w → E.Term (Source.context Ω) t a D u b F
  terms v w p = E.term (Forward.term v) (Forward.term w)
    (equality (R.Term.realizes v) (R.Term.realizes w) p)

  substitutions : (Ω : S.Context n) (Ψ : S.Context m)
    (σ τ : Q.Sub (S.world Ω) (S.world Ψ)) (left right : C.Images n m)
    (ls : (i : Fin m) → S.Realizes Ω (C.at left i) (Q.subTm (S.environment Ψ i) σ))
    (rs : (i : Fin m) → S.Realizes Ω (C.at right i) (Q.subTm (S.environment Ψ i) τ))
    → σ ≡ τ → E.Substitution (Source.context Ω) (Source.context Ψ) left right
  substitutions Ω Ψ σ τ left right ls rs p = E.substitution
    (Sub.substitution Ω Ψ σ left ls) (Sub.substitution Ω Ψ τ right rs)
    (λ i → equality (ls i) (rs i) (cong (Q.subTm (S.environment Ψ i)) p))
