{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryBracketCorrectness where

-- The compiler is the existing data-only structural operation. This layer
-- constructs actual source inhabitants and their substitution-uniform laws.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryAnnotatedCode as Code
import CombinatoryAnnotatedBracket as Compiler
import CombinatoryAbstraction as B
import CombinatoryCatalogueCertificates as Certificates
import CombinatoryDeclarationRealization as Declarations
import CombinatoryLogical as L
import CatalogueStages as St
import CombinatoryAnnotatedSubstitution as Substitution
private module S = A.CatalogueSource

abstract-type : ∀ {Γ a} (D : C.Ty Γ a) → C.RankedTy (C.ext Γ D) → C.RankedTy Γ
abstract-type {a = a} D (b , E) = max (suc a) b , C.Pi D E

module InContext {n : Nat} (Ω : S.Context n) (a : Nat)
  (D : S.Code n) (D′ : C.Tm (S.world Ω)) (rd : S.Realizes Ω D D′)
  (pd : C.tyOf D′ ≡ (zero , C.U a)) where
  Γ = S.world Ω
  domain = C.El a D′ pd
  extended = S.extend Ω a D D′ rd pd
  program : S.Code (suc n) → S.Code n
  program = Compiler.compile-fixed (S.declaration Ω) a D

  record Result (t : S.Code (suc n)) (body : C.Tm (C.ext Γ domain)) : Set where
    field
      value : C.Tm Γ
      realizes : S.Realizes Ω (program t) value
      sorted : C.tyOf value ≡ abstract-type domain (C.tyOf body)
      law : B.Law domain body value

  retarget : ∀ {t u v} → u ≡ v → Result t u → Result t v
  retarget p r = record
    { value = Result.value r
    ; realizes = Result.realizes r
    ; sorted = Result.sorted r ∙ cong (λ v → abstract-type domain (C.tyOf v)) p
    ; law = subst (λ v → B.Law domain v (Result.value r)) p (Result.law r)
    }

  module Constant (r : Nat) (T t : S.Code n)
    (T′ t′ : C.Tm Γ) (rT : S.Realizes Ω T T′) (rt : S.Realizes Ω t t′)
    (pT : C.tyOf T′ ≡ (zero , C.U r))
    (pt : C.tyOf t′ ≡ (r , C.El r T′ pT)) where
    module Output = B.Constant Ω r a T D t T′ D′ t′ rT rd rt pT pd pt
    value = Output.value
    realizes = Output.realizes
    sorted : C.tyOf value ≡ abstract-type domain (C.tyOf (C.subTm t′ (C.wk domain)))
    sorted = Output.sorted ∙ sym (cong (abstract-type domain)
      (cong (λ X → C.subRanked X (C.wk domain)) pt))
    law = Output.law

  universe : (i : Nat) → Result (S.universe i) (C.univ i)
  universe i = retarget (C.univ-sub i (C.wk domain)) record
    { value = Out.value
    ; realizes = Out.realizes
    ; sorted = Out.sorted
    ; law = Out.law
    }
    where
    module Out = Constant zero (S.universe zero) (S.universe i) (C.univ zero) (C.univ i)
      (S.universe-code zero) (S.universe-code i) refl (λ j → zero , sym (C.El-univ zero) j)

  atom : (h : Code.CatalogueAtom) → Result (S.atom h)
    (C.subTm (A.catalogue-closed h) (C.eps {Γ = C.ext Γ domain}))
  atom h = retarget body-path record
    { value = Out.value
    ; realizes = Out.realizes
    ; sorted = Out.sorted
    ; law = Out.law
    }
    where
    module Classifier = Certificates.InContext Ω h
    module Out = Constant (Code.catalogue-rank h)
      (S.rename (λ ()) (Code.classifier-program h)) (S.atom h)
      Classifier.value (C.subTm (A.catalogue-closed h) (C.eps {Γ = Γ}))
      Classifier.realizes (S.atom-code h) Classifier.sorted Classifier.classifies
    body-path : C.subTm (C.subTm (A.catalogue-closed h) (C.eps {Γ = Γ})) (C.wk domain)
      ≡ C.subTm (A.catalogue-closed h) (C.eps {Γ = C.ext Γ domain})
    body-path = C.tm-comp (A.catalogue-closed h) C.eps (C.wk domain)
      ∙ cong (C.subTm (A.catalogue-closed h)) (C.eta-empty (C.comp C.eps (C.wk domain)))

  newest : Result (S.var fzero) (C.q domain)
  newest = record
    { value = Out.value
    ; realizes = Out.realizes
    ; sorted = Out.sorted
    ; law = Out.law
    }
    where module Out = B.Identity Ω a D D′ rd pd

  older : (i : Fin n) → Result (S.var (fsuc i))
    (C.subTm (S.environment Ω i) (C.wk domain))
  older i = record
    { value = Out.value
    ; realizes = Out.realizes
    ; sorted = Out.sorted
    ; law = Out.law
    }
    where
    cls = Declarations.Catalogue.classify Ω i
    module Out = Constant (fst (S.declaration Ω i)) (snd (S.declaration Ω i)) (S.var i)
      (Declarations.Catalogue.value cls) (S.environment Ω i)
      (Declarations.Catalogue.realizes cls) (S.variable-code i)
      (Declarations.Catalogue.sorted cls) (Declarations.Catalogue.classifies cls)

  -- The only recursive premises in the application branch are the four
  -- actual input children; type-family quotation is not a further premise.
  module Application (b c : Nat) (E F f x : S.Code (suc n))
    (E′ F′ f′ x′ : C.Tm (C.ext Γ domain))
    (pE : C.tyOf E′ ≡ (zero , C.U b))
    (pF : C.tyOf F′ ≡ (suc b , C.Pi (C.El b E′ pE) (C.U c)))
    (pf : C.tyOf f′ ≡ (max (suc b) c , C.Pi (C.El b E′ pE)
      (L.productFamily b c (E′ , pE) (F′ , pF))))
    (px : C.tyOf x′ ≡ (b , C.El b E′ pE))
    (rE : Result E E′) (rF : Result F F′)
    (rf : Result f f′) (rx : Result x x′) where
    module Output = Substitution.Substitution Ω a b c
      D (program E) (program F) (program f) (program x)
      D′ (Result.value rE) (Result.value rF) (Result.value rf) (Result.value rx)
      rd (Result.realizes rE) (Result.realizes rF) (Result.realizes rf) (Result.realizes rx)
      pd E′ pE (Result.sorted rE ∙ cong (abstract-type domain) pE) (Result.law rE)
      F′ pF (Result.sorted rF ∙ cong (abstract-type domain) pF) (Result.law rF)
      f′ x′ pf px
      (Result.sorted rf ∙ cong (abstract-type domain) pf)
      (Result.sorted rx ∙ cong (abstract-type domain) px)
      (Result.law rf) (Result.law rx)
    result : Result (S.application b c E F f x)
      (C.runAp (C.makeAp (C.El b E′ pE) (L.productFamily b c (E′ , pE) (F′ , pF)) pf px))
    result = record
      { value = Output.value
      ; realizes = Output.realizes
      ; sorted = Output.sorted
      ; law = Output.law
      }

  compile : ∀ {t body} → S.Realizes extended t body → Result t body
  compile (S.universe-code i) = universe i
  compile (S.atom-code h) = atom h
  compile (S.variable-code i) = St.fin-cases
    (λ i → Result (S.var i) (S.environment extended i)) i newest older
  compile (S.application-code b c {E} {F} {f} {x} {E′} {F′} {f′} {x′}
    rE rF rf rx pE pF pf px) = Application.result b c E F f x E′ F′ f′ x′
      pE pF pf px (compile rE) (compile rF) (compile rf) (compile rx)
