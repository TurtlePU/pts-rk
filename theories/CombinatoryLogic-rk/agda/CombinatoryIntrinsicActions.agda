{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryIntrinsicActions where

-- Exact four-child code action and finite substitution composition. The
-- typing derivations are constructed in the independent six-rule grammar.
-- Only raw expansion equalities are reused from the native-syntax companions;
-- their typing soundness/serialization results are never invoked here.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import BoundedReduction as Raw
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedOpening as CodeAction
import CombinatoryAnnotatedOpeningProofs as Opening
import CombinatoryRawBracket as Erase
import DependentBracketImages as Runtime
import CombinatoryIntrinsicCertificates as C
import CombinatoryIntrinsicCertificatesNative as CN
import CombinatoryExpansionTyping as E
import CombinatoryExpansionSubstitutions as Sub
import CombinatoryExpansionActions as Action
private module Code = A.Syntax A.CatalogueAtom
private variable l m n : Nat

replace = CodeAction.replace

-- Used raw equalities: CN.expand-agrees, Opening.erase-replace and
-- Runtime.expand-replace. None assumes native typing or normalization.
expand-replace : (σ : Fin m → Code.Code n) (t : Code.Code m)
  → C.expand (replace σ t) ≡ Raw.replace (λ i → C.expand (σ i)) (C.expand t)
expand-replace σ t = CN.expand-agrees (replace σ t)
  ∙ cong Runtime.expand (Opening.erase-replace σ t)
  ∙ Runtime.expand-replace (λ i → Erase.erase (σ i)) (Erase.erase t)
  ∙ cong₂ Raw.replace (funExt (λ i → sym (CN.expand-agrees (σ i)))) (sym (CN.expand-agrees t))

opened-replace : (σ : Fin m → Code.Code n) (F : Code.Code m)
  → C.opened (replace σ F) ≡ Raw.replace (Raw.liftSubstitution (λ i → C.expand (σ i))) (C.opened F)
opened-replace σ F = cong (λ t → Raw.app (Raw.shift t) (Raw.var fzero)) (expand-replace σ F)
  ∙ sym (cong (λ t → Raw.app t (Raw.var fzero))
      (Action.replace-shift (λ i → C.expand (σ i)) (C.expand F)))

images-at : (σ : C.Images n m) (i : Fin m) → E.at (C.images σ) i ≡ C.expand (C.at σ i)
images-at C.nil ()
images-at (C.cons t σ) i = St.fin-cases
  (λ i → E.at (C.images (C.cons t σ)) i ≡ C.expand (C.at (C.cons t σ) i))
  i refl (images-at σ)

coherent-at : {Γ : C.Context n} {σ : C.Images n m}
  → C.CoherentImages Γ σ → (i : Fin m) → C.Coherent Γ (C.at σ i)
coherent-at C.nil ()
coherent-at (C.cons {t = t} {σ = σ} p q) i = St.fin-cases
  (λ i → C.Coherent _ (C.at (C.cons t σ) i)) i p (coherent-at q)

pointwise : {Γ : C.Context n} {Δ : C.Context m} {σ : C.Images n m}
  → C.Sub Γ Δ σ → Sub.Pointwise (C.context Γ) (C.context Δ) (λ i → C.expand (C.at σ i))
pointwise {Γ = Γ} {Δ} {σ} p i = transport
  (λ j → E.Typing (C.context Γ) (images-at σ i j)
    (Sub.replace-cong (E.at (C.images σ)) (λ i → C.expand (C.at σ i)) (images-at σ) (E.lookup (C.context Δ) i) j))
  (Action.pointwise (C.Sub.typed p) i)

retype : {Γ : E.Context n} {t u T U : E.Shape n}
  → t ≡ u → T ≡ U → E.Typing Γ t T → E.Typing Γ u U
retype {Γ = Γ} p q h = transport (λ i → E.Typing Γ (p i) (q i)) h

coherent : {Γ : C.Context n} {Δ : C.Context m} {σ : C.Images n m} {t : Code.Code m}
  → C.Sub Γ Δ σ → C.Coherent Δ t → C.Coherent Γ (replace (C.at σ) t)
coherent p (C.universe r) = C.universe r
coherent p (C.atom h) = C.atom h
coherent p (C.free i) = coherent-at (C.Sub.coherent p) i
coherent {σ = σ} p (C.application {D = D} {F} {f} {x} d e h y hD hF hf hx) = C.application
  (coherent p d) (coherent p e) (coherent p h) (coherent p y)
  (retype (sym (expand-replace (C.at σ) D)) refl (Action.action (pointwise p) hD))
  (retype (sym (expand-replace (C.at σ) F))
    (cong (λ D → Raw.pi D _) (sym (expand-replace (C.at σ) D))) (Action.action (pointwise p) hF))
  (retype (sym (expand-replace (C.at σ) f))
    (cong₂ Raw.pi (sym (expand-replace (C.at σ) D)) (sym (opened-replace (C.at σ) F)))
    (Action.action (pointwise p) hf))
  (retype (sym (expand-replace (C.at σ) x)) (sym (expand-replace (C.at σ) D)) (Action.action (pointwise p) hx))

form : {Γ : C.Context n} {Δ : C.Context m} {σ : C.Images n m} {r : Nat} {D : Code.Code m}
  → C.Sub Γ Δ σ → C.Form Δ r D → C.Form Γ r (replace (C.at σ) D)
form {σ = σ} {D = D} p q = C.form (C.Sub.domain p) (coherent p (C.Form.coherent q))
  (retype (sym (expand-replace (C.at σ) D)) refl (Action.action (pointwise p) (C.Form.sorted q)))

term : {Γ : C.Context n} {Δ : C.Context m} {σ : C.Images n m} {r : Nat} {t D : Code.Code m}
  → C.Sub Γ Δ σ → C.Has Δ t r D → C.Has Γ (replace (C.at σ) t) r (replace (C.at σ) D)
term {σ = σ} {t = t} {D} p q = C.has (form p (C.Has.classifier q)) (coherent p (C.Has.coherent q))
  (retype (sym (expand-replace (C.at σ) t)) (sym (expand-replace (C.at σ) D))
    (Action.action (pointwise p) (C.Has.typed q)))

map : (Fin m → Code.Code n) → C.Images m l → C.Images n l
map σ C.nil = C.nil
map σ (C.cons t τ) = C.cons (replace σ t) (map σ τ)
map-coherent : {Γ : C.Context n} {Δ : C.Context m} {σ : C.Images n m} {τ : C.Images m l}
  → C.Sub Γ Δ σ → C.CoherentImages Δ τ → C.CoherentImages Γ (map (C.at σ) τ)
map-coherent p C.nil = C.nil
map-coherent p (C.cons q qs) = C.cons (coherent p q) (map-coherent p qs)

map-expanded : (σ : C.Images n m) (τ : C.Images m l)
  → C.images (map (C.at σ) τ) ≡ Action.map (E.at (C.images σ)) (C.images τ)
map-expanded σ C.nil = refl
map-expanded σ (C.cons t τ) j = E.cons
  ((expand-replace (C.at σ) t
    ∙ Sub.replace-cong (λ i → C.expand (C.at σ i)) (E.at (C.images σ))
      (λ i → sym (images-at σ i)) (C.expand t)) j)
  (map-expanded σ τ j)

composition : {Γ : C.Context l} {Δ : C.Context m} {Θ : C.Context n}
  {σ : C.Images m l} {τ : C.Images n m}
  → C.Sub Δ Γ σ → C.Sub Θ Δ τ → C.Sub Θ Γ (map (C.at τ) σ)
composition {Γ = Γ} {Θ = Θ} {σ} {τ} p q = C.sub (C.Sub.domain q) (C.Sub.codomain p)
  (map-coherent q (C.Sub.coherent p))
  (subst (E.Substitution (C.context Θ) (C.context Γ)) (sym (map-expanded τ σ))
    (Action.composition (C.Sub.typed p) (C.Sub.typed q)))
