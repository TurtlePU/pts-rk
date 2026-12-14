{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryHereditaryComputation where

-- Equations for the actual implemented hereditary step. Recursive-result
-- equalities are induction hypotheses here, not inputs to the evaluator.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Data.Maybe using (just)
import Cubical.Data.Maybe as Maybe
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryAnnotatedOpening as O
import CombinatoryCanonicalAtoms as Atom
import CombinatoryCanonicalInputs as N
import CombinatoryHereditary as H
import CombinatoryHereditaryViews as V
import CombinatoryPrefixReannotation as P
private module T = A.Syntax A.CatalogueAtom
private variable m n : Nat

function-step : (visit lower : H.Operation) (Γ : C.Context n) (σ : Fin m → T.Code n)
  (Δ : C.Context m) (a : Nat) (D : T.Code m) (body : T.Code (suc m))
  → H.step visit lower Γ σ (C.compile-fixed Δ a D body)
    ≡ H.rebuild-function visit Γ σ (H.function a D body)
function-step visit lower Γ σ Δ a D body = cong
  (Maybe.rec (Maybe.rec (H.plain visit lower Γ σ t) (H.rebuild-product visit Γ σ) (H.product-view t))
    (H.rebuild-function visit Γ σ)) (V.function-compile A.classifier-program Δ a D body)
  where t = C.compile-fixed Δ a D body

product-step : (visit lower : H.Operation) (Γ : C.Context n) (σ : Fin m → T.Code n)
  (Δ : C.Context m) (a b : Nat) (D : T.Code m) (body : T.Code (suc m))
  → H.step visit lower Γ σ (Atom.product Δ a b D body)
    ≡ H.rebuild-product visit Γ σ (H.product a b D body)
product-step visit lower Γ σ Δ a b D body = cong
  (Maybe.rec (Maybe.rec (H.plain visit lower Γ σ t) (H.rebuild-product visit Γ σ) (H.product-view t))
    (H.rebuild-function visit Γ σ)) (V.function-product Δ a b D body)
  ∙ cong (Maybe.rec (H.plain visit lower Γ σ t) (H.rebuild-product visit Γ σ))
    (V.product-product Δ a b D body)
  where t = Atom.product Δ a b D body

neutral-step : (visit lower : H.Operation) (Γ : C.Context n) (σ : Fin m → T.Code n)
  {t : T.Code m} → N.Neutral t → H.step visit lower Γ σ t ≡ H.plain visit lower Γ σ t
neutral-step visit lower Γ σ {t} nt = cong
  (Maybe.rec (Maybe.rec (H.plain visit lower Γ σ t) (H.rebuild-product visit Γ σ) (H.product-view t))
    (H.rebuild-function visit Γ σ)) (N.neutral-function nt)
  ∙ cong (Maybe.rec (H.plain visit lower Γ σ t) (H.rebuild-product visit Γ σ)) (N.neutral-product nt)

function-result : (visit : H.Operation) (Γ : C.Context n) (σ : Fin m → T.Code n)
  (a : Nat) (D : T.Code m) (body : T.Code (suc m)) (D′ : T.Code n) (body′ : T.Code (suc n))
  → visit Γ σ D ≡ just D′
  → visit (Atom.extend Γ a D′) (H.lift σ) body ≡ just body′
  → H.rebuild-function visit Γ σ (H.function a D body) ≡ just (C.compile-fixed Γ a D′ body′)
function-result visit Γ σ a D body D′ body′ de be =
  cong (λ d → P.choose d (λ D′ → P.choose (visit (Atom.extend Γ a D′) (H.lift σ) body)
    (λ b → just (C.compile-fixed Γ a D′ b)))) de
  ∙ cong (λ b → P.choose b (λ v → just (C.compile-fixed Γ a D′ v))) be

product-result : (visit : H.Operation) (Γ : C.Context n) (σ : Fin m → T.Code n)
  (a b : Nat) (D : T.Code m) (body : T.Code (suc m)) (D′ : T.Code n) (body′ : T.Code (suc n))
  → visit Γ σ D ≡ just D′
  → visit (Atom.extend Γ a D′) (H.lift σ) body ≡ just body′
  → H.rebuild-product visit Γ σ (H.product a b D body) ≡ just (Atom.product Γ a b D′ body′)
product-result visit Γ σ a b D body D′ body′ de be =
  cong (λ d → P.choose d (λ D′ → P.choose (visit (Atom.extend Γ a D′) (H.lift σ) body)
    (λ v → just (Atom.product Γ a b D′ v)))) de
  ∙ cong (λ v → P.choose v (λ w → just (Atom.product Γ a b D′ w))) be

application-result : (visit lower : H.Operation) (Γ : C.Context n) (σ : Fin m → T.Code n)
  (a b : Nat) (D E f x : T.Code m) (f′ x′ : T.Code n)
  → visit Γ σ f ≡ just f′ → visit Γ σ x ≡ just x′
  → H.plain visit lower Γ σ (T.application a b D E f x)
    ≡ H.apply lower Γ a b (O.replace σ D) (O.replace σ E) f′ x′
application-result visit lower Γ σ a b D E f x f′ x′ fe xe =
  cong (λ v → P.choose v (λ f′ → P.choose (visit Γ σ x)
    (λ x′ → H.apply lower Γ a b (O.replace σ D) (O.replace σ E) f′ x′))) fe
  ∙ cong (λ v → P.choose v (λ x′ → H.apply lower Γ a b (O.replace σ D) (O.replace σ E) f′ x′)) xe

apply-function : (lower : H.Operation) (Γ Δ : C.Context n) (a b r : Nat)
  (D E A x : T.Code n) (body : T.Code (suc n))
  → H.apply lower Γ a b D E (C.compile-fixed Δ r A body) x ≡ lower Γ (O.single x) body
apply-function lower Γ Δ a b r D E A x body = cong
  (Maybe.rec (just (T.application a b D E (C.compile-fixed Δ r A body) x))
    (λ view → lower Γ (O.single x) (H.Function.body view)))
  (V.function-compile A.classifier-program Δ r A body)

apply-neutral : (lower : H.Operation) (Γ : C.Context n) (a b : Nat) (D E f x : T.Code n)
  → N.Neutral f → H.apply lower Γ a b D E f x ≡ just (T.application a b D E f x)
apply-neutral lower Γ a b D E f x nf = cong
  (Maybe.rec (just (T.application a b D E f x)) (λ view → lower Γ (O.single x) (H.Function.body view)))
  (N.neutral-function nf)
