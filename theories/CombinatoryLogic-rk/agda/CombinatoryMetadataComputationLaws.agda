{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryMetadataComputationLaws where

open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Data.Maybe using (just)
import Cubical.Data.Maybe as Maybe
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryAnnotatedOpening as O
import CombinatoryAnnotatedOpeningProofs as OP
import CombinatoryCanonicalAtoms as Atom
import CombinatoryCanonicalMetadata as Canon
import CombinatoryCanonicalInputs as N
import CombinatoryHereditary as H
import CombinatoryHereditaryViews as V
import CombinatoryMetadataHereditary as M
import CombinatoryPrefixReannotation as P
private module T = A.Syntax A.CatalogueAtom
private variable m n : Nat

function-step : (visit lower : H.Operation) (Γ : C.Context n) (σ : Fin m → T.Code n)
  (Δ : C.Context m) (a : Nat) (D : T.Code m) (body : T.Code (suc m))
  → M.step visit lower Γ σ (C.compile-fixed Δ a D body) ≡ H.rebuild-function visit Γ σ (H.function a D body)
function-step visit lower Γ σ Δ a D body = cong
  (Maybe.rec (Maybe.rec (M.plain visit lower Γ σ t) (H.rebuild-product visit Γ σ) (H.product-view t))
    (H.rebuild-function visit Γ σ)) (V.function-compile A.classifier-program Δ a D body)
  where t = C.compile-fixed Δ a D body

product-step : (visit lower : H.Operation) (Γ : C.Context n) (σ : Fin m → T.Code n)
  (Δ : C.Context m) (a b : Nat) (D : T.Code m) (body : T.Code (suc m))
  → M.step visit lower Γ σ (Atom.product Δ a b D body) ≡ H.rebuild-product visit Γ σ (H.product a b D body)
product-step visit lower Γ σ Δ a b D body = cong
  (Maybe.rec (Maybe.rec (M.plain visit lower Γ σ t) (H.rebuild-product visit Γ σ) (H.product-view t))
    (H.rebuild-function visit Γ σ)) (V.function-product Δ a b D body)
  ∙ cong (Maybe.rec (M.plain visit lower Γ σ t) (H.rebuild-product visit Γ σ)) (V.product-product Δ a b D body)
  where t = Atom.product Δ a b D body

neutral-step : (visit lower : H.Operation) (Γ : C.Context n) (σ : Fin m → T.Code n)
  {Δ : C.Context m} {t : T.Code m} → Canon.Neutral Δ t
  → M.step visit lower Γ σ t ≡ M.plain visit lower Γ σ t
neutral-step visit lower Γ σ {t = t} nt = cong
  (Maybe.rec (Maybe.rec (M.plain visit lower Γ σ t) (H.rebuild-product visit Γ σ) (H.product-view t))
    (H.rebuild-function visit Γ σ)) (N.neutral-function (Canon.neutral-normal nt))
  ∙ cong (Maybe.rec (M.plain visit lower Γ σ t) (H.rebuild-product visit Γ σ)) (N.neutral-product (Canon.neutral-normal nt))

application-result : (visit lower : H.Operation) (Γ : C.Context n) (σ : Fin m → T.Code n)
  (Δ : C.Context m) (a b : Nat) (D : T.Code m) (body : T.Code (suc m)) (f x : T.Code m)
  (D′ : T.Code n) (body′ : T.Code (suc n)) (f′ x′ : T.Code n)
  → visit Γ σ D ≡ just D′
  → visit (Atom.extend Γ a D′) (H.lift σ) body ≡ just body′
  → visit Γ σ f ≡ just f′ → visit Γ σ x ≡ just x′
  → M.plain visit lower Γ σ (T.application a b D (C.compile-fixed Δ a D body) f x)
    ≡ H.apply lower Γ a b D′ (C.compile-fixed Γ a D′ body′) f′ x′
application-result visit lower Γ σ Δ a b D body f x D′ body′ f′ x′ de be fe xe =
  cong (λ family → P.choose family (λ body → P.choose (visit Γ σ D)
    (λ D′ → P.choose (visit (Atom.extend Γ a D′) (H.lift σ) body)
      (λ body′ → P.choose (visit Γ σ f) (λ f′ → P.choose (visit Γ σ x)
        (λ x′ → H.apply lower Γ a b D′ (C.compile-fixed Γ a D′ body′) f′ x′))))))
    (OP.compile-opens A.classifier-program Δ a D body)
  ∙ cong (λ domain → P.choose domain (λ D′ → P.choose (visit (Atom.extend Γ a D′) (H.lift σ) body)
      (λ body′ → P.choose (visit Γ σ f) (λ f′ → P.choose (visit Γ σ x)
        (λ x′ → H.apply lower Γ a b D′ (C.compile-fixed Γ a D′ body′) f′ x′))))) de
  ∙ cong (λ family → P.choose family (λ body′ → P.choose (visit Γ σ f)
      (λ f′ → P.choose (visit Γ σ x) (λ x′ → H.apply lower Γ a b D′ (C.compile-fixed Γ a D′ body′) f′ x′)))) be
  ∙ cong (λ function → P.choose function (λ f′ → P.choose (visit Γ σ x)
      (λ x′ → H.apply lower Γ a b D′ (C.compile-fixed Γ a D′ body′) f′ x′))) fe
  ∙ cong (λ argument → P.choose argument (λ x′ → H.apply lower Γ a b D′ (C.compile-fixed Γ a D′ body′) f′ x′)) xe
