{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryForwardFrames where

-- Forward representation keeps a literal original raw subject. Frames move
-- only independent source contexts and values; no native typing is assumed.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (J; substRefl)
import Cubical.HITs.PropositionalTruncation as PT
open PT using (∥_∥₁; ∣_∣₁; squash₁)
open import FiniteSyntax using (Fin)
import StrongCombinatory as C
import AnnotatedCombinatorySource as Annotated
import CombinatoryOriginalGraph as G
import CombinatoryRepresentationFrames as F
import CombinatoryQuotientTypeCodes as Codes
import CombinatoryQuotientAbstraction as Lambda
import CombinatoryNativeAnnotations as Ann
import BoundedReduction as Raw
private module S = Annotated.CatalogueSource

World : Nat → Set
World n = Σ C.Con (G.Environment n)

actual : ∀ {n} → S.Context n → World n
actual Ω = S.world Ω , S.environment Ω

Domain : Nat → Nat → Set
Domain n a = Σ (World n) (λ X → C.Ty (fst X) a)

extension : ∀ {n a} → Domain n a → World (suc n)
extension ((Γ , ν) , D) = C.ext Γ D , C.extendEnv ν D

pull : ∀ {n} {X Y : World n} → X ≡ Y → C.Tm (fst Y) → C.Tm (fst X)
pull p = F.pull-term (cong fst p)
pull-type : ∀ {n r} {X Y : World n} → X ≡ Y → C.Ty (fst Y) r → C.Ty (fst X) r
pull-type p = F.pull-type (cong fst p)

record Witness {n} (Ω : S.Context n) (v : C.Tm (S.world Ω)) (t : Raw.Raw Nat n) : Set where
  constructor witness
  field
    code : S.Code n
    realizes : S.Realizes Ω code v
    forward : Raw.Steps (Ann.expand code) t

Forward : ∀ {n} (Ω : S.Context n) → C.Tm (S.world Ω) → Raw.Raw Nat n → Set
Forward Ω v t = ∥ Witness Ω v t ∥₁

retarget : ∀ {n Ω v w t} → v ≡ w → Forward {n} Ω v t → Forward Ω w t
retarget {Ω = Ω} {t = t} p = subst (λ v → Forward Ω v t) p

pull-universe : ∀ {n} {X Y : World n} (p : X ≡ Y) (r : Nat)
  → pull p (C.univ r) ≡ C.univ r
pull-universe {X = X} p r = J (λ Y p → pull p (C.univ r) ≡ C.univ r)
  (substRefl {B = C.Tm} (C.univ r)) p

pull-variable : ∀ {n} {X Y : World n} (p : X ≡ Y) (i : Fin n)
  → pull p (snd Y i) ≡ snd X i
pull-variable {X = X} p i = J (λ Y p → pull p (snd Y i) ≡ snd X i)
  (substRefl {B = C.Tm} (snd X i)) p

pull-code : ∀ {n r} {X Y : World n} (p : X ≡ Y) (D : C.Ty (fst Y) r)
  → pull p (Codes.code D) ≡ Codes.code (pull-type p D)
pull-code {r = r} {X = X} p = J
  (λ Y p → (D : C.Ty (fst Y) r) → pull p (Codes.code D) ≡ Codes.code (pull-type p D))
  (λ D → substRefl {B = C.Tm} (Codes.code D)
    ∙ cong Codes.code (sym (substRefl {B = λ Γ → C.Ty Γ r} D))) p

domain-path : ∀ {n a} {X Y : World n} (p : X ≡ Y) (D : C.Ty (fst Y) a)
  {E : C.Ty (fst X) a} → E ≡ pull-type p D → (X , E) ≡ (Y , D)
domain-path {a = a} {X = X} p = J
  (λ Y p → (D : C.Ty (fst Y) a) {E : C.Ty (fst X) a}
    → E ≡ pull-type p D → (X , E) ≡ (Y , D))
  (λ D e → cong (λ T → X , T) (e ∙ substRefl {B = λ Γ → C.Ty Γ a} D)) p

abstraction-pull : ∀ {n a} {X Y : Domain n a} (p : X ≡ Y)
  (t : C.Tm (fst (extension Y)))
  → Lambda.abstraction (snd X) (pull (cong extension p) t)
    ≡ pull (cong fst p) (Lambda.abstraction (snd Y) t)
abstraction-pull {X = X} p = J
  (λ Y p → (t : C.Tm (fst (extension Y)))
    → Lambda.abstraction (snd X) (pull (cong extension p) t)
      ≡ pull (cong fst p) (Lambda.abstraction (snd Y) t))
  (λ t → cong (Lambda.abstraction (snd X)) (substRefl {B = C.Tm} t)
    ∙ sym (substRefl {B = C.Tm} (Lambda.abstraction (snd X) t))) p

product-pull : ∀ {n a b} {X Y : Domain n a} (p : X ≡ Y)
  (E : C.Ty (fst (extension Y)) b)
  → C.Pi (snd X) (pull-type (cong extension p) E)
    ≡ pull-type (cong fst p) (C.Pi (snd Y) E)
product-pull {b = b} {X = X} p = J
  (λ Y p → (E : C.Ty (fst (extension Y)) b)
    → C.Pi (snd X) (pull-type (cong extension p) E)
      ≡ pull-type (cong fst p) (C.Pi (snd Y) E))
  (λ E → cong (C.Pi (snd X)) (substRefl {B = λ Γ → C.Ty Γ b} E)
    ∙ sym (substRefl {B = λ Γ → C.Ty Γ _} (C.Pi (snd X) E))) p

pull-congruence : ∀ {n} {X Y : World n} (p q : X ≡ Y) (v : C.Tm (fst Y))
  → pull p v ≡ pull q v
pull-congruence p q v = cong (λ e → F.pull-term e v)
  (C.setCon _ _ (cong fst p) (cong fst q))
