{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryContextAlignment where

-- Equal source worlds with equal displayed variable environments transport
-- exact annotated realizations. This is ordinary source substitution and
-- comprehension; no native interpretation or context injectivity is used.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (J; substRefl; fromPathP; toPathP; subst-filler; transport-filler)
open import FiniteSyntax using (Fin)
import StrongCombinatory as Q
import AnnotatedCombinatorySource as A
import CombinatoryRealizedAlgebra as R
import CombinatoryRealizationNaturality as Natural
import CombinatoryStrongRepresentation as Rep
private module S = A.CatalogueSource
private variable n : Nat

record Related (Ω Ψ : S.Context n) : Set where
  constructor related
  field
    world : S.world Ω ≡ S.world Ψ
    variables : PathP (λ i → Fin n → Q.Tm (world i)) (S.environment Ω) (S.environment Ψ)

path-arrow : {Γ Δ : Q.Con} → Γ ≡ Δ → Q.Sub Δ Γ
path-arrow {Γ} p = subst (λ Δ → Q.Sub Δ Γ) p Q.id

path-term : {Γ Δ : Q.Con} (p : Γ ≡ Δ) (t : Q.Tm Γ)
  → Q.subTm t (path-arrow p) ≡ subst Q.Tm p t
path-term {Γ} p = J (λ Δ p → (t : Q.Tm Γ) → Q.subTm t (path-arrow p) ≡ subst Q.Tm p t)
  (λ t → cong (Q.subTm t) (substRefl {B = λ Δ → Q.Sub Δ Γ} (Q.id {Γ = Γ})) ∙ Q.tm-id t ∙ sym (substRefl {B = Q.Tm} t)) p

rename-id : (t : S.Code n) → S.rename (λ i → i) t ≡ t
rename-id (S.universe r) = refl
rename-id (S.atom h) = refl
rename-id (S.var i) = refl
rename-id (S.application a b D F f x) i =
  S.application a b (rename-id D i) (rename-id F i) (rename-id f i) (rename-id x i)

realizes : {Ω Ψ : S.Context n} (p : Related Ω Ψ) {t : S.Code n} {v : Q.Tm (S.world Ω)}
  → S.Realizes Ω t v → S.Realizes Ψ t (subst Q.Tm (Related.world p) v)
realizes {Ω = Ω} {Ψ} p {t} {v} rt =
  transport (λ i → S.Realizes Ψ (rename-id t i) (path-term (Related.world p) v i))
    (Natural.Catalogue.rename-realizes Ω Ψ (λ i → i) (path-arrow (Related.world p))
      (λ k → path-term (Related.world p) (S.environment Ω k)
        ∙ fromPathP (λ i → Related.variables p i k)) rt)

module Move {Γ Δ : Q.Con} (p : Γ ≡ Δ) (r : Nat) (v : Q.Tm Γ)
  (pv : Q.tyOf v ≡ (zero , Q.U r)) where
  value = subst Q.Tm p v
  values : PathP (λ i → Q.Tm (p i)) v value
  values = subst-filler Q.Tm p v
  sorted : Q.tyOf value ≡ (zero , Q.U r)
  sorted = transport (λ i → Q.tyOf (values i) ≡ (zero , Q.U {Γ = p i} r)) pv
  sorts : PathP (λ i → Q.tyOf (values i) ≡ (zero , Q.U {Γ = p i} r)) pv sorted
  sorts = transport-filler (λ i → Q.tyOf (values i) ≡ (zero , Q.U {Γ = p i} r)) pv
  decoded : PathP (λ i → Q.Ty (p i) r) (Q.El r v pv) (Q.El r value sorted)
  decoded i = Q.El r (values i) (sorts i)

type : {Ω Ψ : S.Context n} {r : Nat} {D : S.Code n} (p : Related Ω Ψ)
  → R.Type Ω r D → R.Type Ψ r D
type p A = R.type (Move.value (Related.world p) _ (R.Type.value A) (R.Type.sorted A))
  (realizes p (R.Type.realizes A))
  (Move.sorted (Related.world p) _ (R.Type.value A) (R.Type.sorted A))

decode : {Ω Ψ : S.Context n} {r : Nat} {D : S.Code n} (p : Related Ω Ψ) (A : R.Type Ω r D)
  → PathP (λ i → Q.Ty (Related.world p i) r) (R.decode A) (R.decode (type p A))
decode p A = Move.decoded (Related.world p) _ (R.Type.value A) (R.Type.sorted A)

empty : Related S.empty S.empty
empty = related refl refl

extend : {Ω Ψ : S.Context n} {r : Nat} {D F : S.Code n}
  (p : Related Ω Ψ) (A : R.Type Ω r D) (B : R.Type Ψ r F)
  → PathP (λ i → Q.Ty (Related.world p i) r) (R.decode A) (R.decode B)
  → Related (R.extend A) (R.extend B)
extend {n = n} {Ω = Ω} {Ψ} {r} {D} {F} p A B q = related (λ i → Q.ext (Related.world p i) (q i))
  (toPathP (cong (subst (λ Γ → Fin (suc n) → Q.Tm Γ) (λ i → Q.ext (Related.world p i) (q i)))
      (Rep.environment-extension Ω r D (R.Type.value A) (R.Type.realizes A) (R.Type.sorted A))
    ∙ fromPathP (λ i → Q.extendEnv (Related.variables p i) (q i))
    ∙ sym (Rep.environment-extension Ψ r F (R.Type.value B) (R.Type.realizes B) (R.Type.sorted B))))
