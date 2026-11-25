{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryLiteralHeadProofs where

-- Exact native agreement is proof-only; the fixed table itself is pure data.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import CatalogueStages
import CatalogueBasis as Basis
import CombinatoryAnnotatedCode as A
import CombinatoryLiteralReadback as L
import CombinatoryLiteralReadbackProofs as Read
import CombinatoryLiteralHeads as H
import NativeCatalogueTelescope as T
import BoundedReduction as Raw
import CombinatoryRawBracket as C
import DependentBracketImages as I
private variable n k r : Nat

telescope : {rs : Ranks k} → H.Telescope n rs r → T.Telescope n rs r
telescope (H.end t) = T.end (Read.native t)
telescope (H.bind A ts) = T.bind (Read.native A) (telescope ts)

term-agrees : {rs : Ranks k} (ts : H.Telescope n rs r)
  → Read.native (H.term ts) ≡ T.term (telescope ts)
term-agrees (H.end t) = refl
term-agrees (H.bind A ts) = cong (Raw.pi (Read.native A)) (term-agrees ts)

cut-agrees : {rs : Ranks k} (ts : H.Telescope n rs r)
  (j : Fin (suc k)) (d : Nat)
  → telescope (H.cut ts j d) ≡ T.cut (telescope ts) j d
cut-agrees {r = r} (H.end t) j d = fin-cases
  (λ j → telescope (H.cut (H.end {r = r} t) j d)
    ≡ T.cut (telescope (H.end {r = r} t)) j d) j refl (λ ())
cut-agrees {rs = a ∷ rs} (H.bind A ts) j d = fin-cases
  (λ j → telescope (H.cut (H.bind {a = a} A ts) j d)
    ≡ T.cut (telescope (H.bind {a = a} A ts)) j d) j
  refl (λ q → cong (T.bind (Read.native A)) (cut-agrees ts q d))

domain-agrees : {rs : Ranks k} (ts : H.Telescope n rs r) (j : Fin k)
  → telescope (H.domain-telescope ts j) ≡ T.domain-telescope (telescope ts) j
domain-agrees (H.end t) ()
domain-agrees {rs = a ∷ rs} (H.bind A ts) j = fin-cases
  (λ j → telescope (H.domain-telescope (H.bind {a = a} A ts) j)
    ≡ T.domain-telescope (telescope (H.bind {a = a} A ts)) j) j
  refl (λ q → cong (T.bind (Read.native A)) (domain-agrees ts q))

exposed-agrees : {rs : Ranks k} (ts : H.Telescope n rs r) (e : Fin (suc k))
  → Read.native (H.exposed ts e) ≡ T.exposed (telescope ts) e
exposed-agrees (H.end t) e = refl
exposed-agrees {rs = a ∷ rs} (H.bind A ts) e = fin-cases
  (λ e → Read.native (H.exposed (H.bind {a = a} A ts) e)
    ≡ T.exposed (telescope (H.bind {a = a} A ts)) e) e
  (cong (Raw.pi (Read.native A)) (term-agrees ts))
  (λ q → cong (Raw.lam (Read.native A)) (exposed-agrees ts q))

fixed-agrees : (h : Basis.Atom) → telescope (H.fixed {n} h) ≡ T.fixed h
fixed-agrees (Basis.K a b) = refl
fixed-agrees (Basis.P a b) = refl
fixed-agrees (Basis.S a b c) = refl
fixed-agrees (Basis.I1 a) = refl
fixed-agrees (Basis.I6 a b) = refl
fixed-agrees (Basis.I7 a b) = refl
fixed-agrees (Basis.P3 a b c) = refl

subject-agrees : (s : Scheme) → Read.native (H.subject {n} s) ≡ T.subject s
subject-agrees (full h e) = exposed-agrees (H.fixed h) e
  ∙ cong (λ ts → T.exposed ts e) (fixed-agrees h)
subject-agrees (sort-tail h j e d) = exposed-agrees (H.cut (H.fixed h) j d) e
  ∙ cong (λ ts → T.exposed ts e)
      (cut-agrees (H.fixed h) j d ∙ cong (λ ts → T.cut ts j d) (fixed-agrees h))
subject-agrees (domain-prefix h j e) = exposed-agrees (H.domain-telescope (H.fixed h) j) e
  ∙ cong (λ ts → T.exposed ts e)
      (domain-agrees (H.fixed h) j ∙ cong (λ ts → T.domain-telescope ts j) (fixed-agrees h))

native-head : (h : A.CatalogueAtom)
  → Read.native (H.head {n} h) ≡ I.expand (C.atom-code h)
native-head (A.base (A.K a b)) = refl
native-head (A.base (A.P a b)) = refl
native-head (A.base (A.S a b c)) = refl
native-head (A.I1 a) = refl
native-head (A.I6 a b) = refl
native-head (A.I7 a b) = refl
native-head (A.P3 a b c) = refl
native-head (A.classifier h) = term-agrees (H.fixed h)
  ∙ cong T.term (fixed-agrees h) ∙ T.fixed-exact h
native-head (A.stage s) = subject-agrees s
