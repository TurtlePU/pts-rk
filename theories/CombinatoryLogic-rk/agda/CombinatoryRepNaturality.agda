{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRepNaturality where

-- Intrinsic literal representations reindex in arbitrary source environments.
-- Fresh universe-family applications are aligned using existing source laws.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import StrongCombinatory as C
private module Code = C.Codes
import CombinatoryLogical as L
import CombinatoryTransport as T
import CombinatoryApplicationChoice as Choice
import CombinatoryFamilyNaturality as Natural

module Application {Γ : C.Con} (a b : Nat) (D E f x : C.Tm Γ)
  (pD : C.tyOf D ≡ (zero , C.U a))
  (pE : C.tyOf E ≡ (suc a , C.Pi (C.El a D pD) (C.U b)))
  (dEx : C.Ap (C.subTm E (C.wk (C.El a D pD))) (C.q (C.El a D pD)))
  (pEx : C.apTy dEx ≡ (zero , C.U b))
  (pf : C.tyOf f ≡ (max (suc a) b , C.Pi (C.El a D pD) (C.ElApp dEx b pEx)))
  (px : C.tyOf x ≡ (a , C.subTy (C.El a D pD) C.id)) where
  domain = C.El a D pD
  family = L.productFamily a b (D , pD) (E , pE)
  canonical : C.Ap (C.subTm E (C.wk domain)) (C.q domain)
  canonical = L.PInstance.dBx a b D E pD pE
  canonical-type : C.apTy canonical ≡ (zero , C.U b)
  canonical-type = L.PInstance.family-type a b D E pD pE
  family-path : C.ElApp dEx b pEx ≡ family
  family-path = L.El-cong b (Choice.same-result dEx canonical (pEx ∙ sym canonical-type))
    pEx canonical-type
  function : C.tyOf f ≡ (max (suc a) b , C.Pi domain family)
  function = pf ∙ λ i → max (suc a) b , C.Pi domain (family-path i)
  argument : C.tyOf x ≡ (a , domain)
  argument = px ∙ λ i → a , C.ty-id domain i
  equal : C.app-guarded domain (C.ElApp dEx b pEx) f x pf px
    ≡ C.runAp (C.makeAp domain family function argument)
  equal = T.runAp-cong (C.ap a b domain (C.ElApp dEx b pEx) pf px)
    (C.makeAp domain family function argument) refl refl
    (T.annotation-path refl family-path)

reindex-env : ∀ {n Γ Δ} → (Fin n → C.Tm Γ) → C.Sub Δ Γ → Fin n → C.Tm Δ
reindex-env ν σ i = C.subTm (ν i) σ

natural : ∀ {n Γ Δ} {ν : Fin n → C.Tm Γ} {code : Code.Code n} {t : C.Tm Γ}
  → C.Rep ν code t → (σ : C.Sub Δ Γ) → C.Rep (reindex-env ν σ) code (C.subTm t σ)
natural {ν = ν} (C.rep-universe i) σ = subst (C.Rep (reindex-env ν σ) (Code.universe i))
  (sym (C.univ-sub i σ)) (C.rep-universe i)
natural {ν = ν} (C.rep-atom h g) σ = subst (C.Rep (reindex-env ν σ) (Code.atom h))
  (sym (C.tm-comp (C.atomTerm h g) C.eps σ
    ∙ cong (C.subTm (C.atomTerm h g)) (C.eta-empty (C.comp C.eps σ)))) (C.rep-atom h g)
natural (C.rep-variable i) σ = C.rep-variable i
natural {ν = ν} (C.rep-application a b {D} {E} {f} {x} {D′} {E′} {f′} {x′}
  rD rE rf rx pD pE dEx pEx pf px) σ =
  subst (C.Rep (reindex-env ν σ) (Code.application a b D E f x))
    (sym M.natural ∙ cong (λ t → C.subTm t σ) (sym A.equal)) represented
  where
  module A = Application a b D′ E′ f′ x′ pD pE dEx pEx pf px
  module M = Natural.Application a b D′ E′ f′ x′ pD pE A.function A.argument σ
  represented : C.Rep (reindex-env ν σ) (Code.application a b D E f x) (C.runAp M.d)
  represented = C.rep-application a b (natural rD σ) (natural rE σ) (natural rf σ) (natural rx σ)
    M.pD′ M.pE (L.PInstance.dBx a b M.D′ M.E′ M.pD′ M.pE)
    (L.PInstance.family-type a b M.D′ M.E′ M.pD′ M.pE) M.pf′
    (L.argument-guard (C.El a M.D′ M.pD′) M.x′ M.px′)
