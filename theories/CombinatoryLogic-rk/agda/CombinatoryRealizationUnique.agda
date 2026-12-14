{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRealizationUnique where

-- Realization of one fully annotated source tree is functional.  This uses
-- its four actual application children, not injectivity of source products.
open import PTSPrelude
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryLogical as L
open import Cubical.Foundations.Prelude using (isProp→PathP)
open import Cubical.Data.Bool using (Bool; true; false; true≢false; false≢true)
open import Cubical.Data.Empty using (rec)
open import FiniteSyntax using (Fin)

module Application {Γ : C.Con} (a b a′ b′ : Nat)
  (D E f x D′ E′ f′ x′ : C.Tm Γ)
  (pD : C.tyOf D ≡ (zero , C.U a))
  (pE : C.tyOf E ≡ (suc a , C.Pi (C.El a D pD) (C.U b)))
  (pf : C.tyOf f ≡ (max (suc a) b , C.Pi (C.El a D pD)
    (L.productFamily a b (D , pD) (E , pE))))
  (px : C.tyOf x ≡ (a , C.El a D pD))
  (pD′ : C.tyOf D′ ≡ (zero , C.U a′))
  (pE′ : C.tyOf E′ ≡ (suc a′ , C.Pi (C.El a′ D′ pD′) (C.U b′)))
  (pf′ : C.tyOf f′ ≡ (max (suc a′) b′ , C.Pi (C.El a′ D′ pD′)
    (L.productFamily a′ b′ (D′ , pD′) (E′ , pE′))))
  (px′ : C.tyOf x′ ≡ (a′ , C.El a′ D′ pD′))
  (ra : a ≡ a′) (rb : b ≡ b′)
  (d : D ≡ D′) (e : E ≡ E′) (h : f ≡ f′) (y : x ≡ x′) where

  private
    pd : PathP (λ i → C.tyOf (d i) ≡ (zero , C.U (ra i))) pD pD′
    pd = isProp→PathP (λ i → C.rankedSet (C.tyOf (d i)) (zero , C.U (ra i))) pD pD′
    domain : (i : I) → C.Ty Γ (ra i)
    domain i = C.El (ra i) (d i) (pd i)
    pe : PathP (λ i → C.tyOf (e i) ≡ (suc (ra i) , C.Pi (domain i) (C.U (rb i)))) pE pE′
    pe = isProp→PathP (λ i → C.rankedSet (C.tyOf (e i))
      (suc (ra i) , C.Pi (domain i) (C.U (rb i)))) pE pE′
    family : (i : I) → C.Ty (C.ext Γ (domain i)) (rb i)
    family i = L.productFamily (ra i) (rb i) (d i , pd i) (e i , pe i)
    ph : PathP (λ i → C.tyOf (h i) ≡ (max (suc (ra i)) (rb i) , C.Pi (domain i) (family i))) pf pf′
    ph = isProp→PathP (λ i → C.rankedSet (C.tyOf (h i))
      (max (suc (ra i)) (rb i) , C.Pi (domain i) (family i))) pf pf′
    py : PathP (λ i → C.tyOf (y i) ≡ (ra i , domain i)) px px′
    py = isProp→PathP (λ i → C.rankedSet (C.tyOf (y i)) (ra i , domain i)) px px′

  equal : C.runAp (C.makeAp {f = f} {x = x} (C.El a D pD)
      (L.productFamily a b (D , pD) (E , pE)) pf px)
    ≡ C.runAp (C.makeAp {f = f′} {x = x′} (C.El a′ D′ pD′)
      (L.productFamily a′ b′ (D′ , pD′) (E′ , pE′)) pf′ px′)
  equal i = C.runAp (C.makeAp {f = h i} {x = y i} (domain i) (family i) (ph i) (py i))

module For (Atom : Set) (closed : Atom → C.Tm C.empty) where
  private module S = A.Source Atom closed

  private
    is-universe is-atom is-var : ∀ {n} → S.Code n → Bool
    is-universe (S.universe _) = true
    is-universe _ = false
    is-atom (S.atom _) = true
    is-atom _ = false
    is-var (S.var _) = true
    is-var _ = false

    label : ∀ {n} → S.Code n → Nat
    label (S.universe i) = i
    label _ = zero
    atom : ∀ {n} → Atom → S.Code n → Atom
    atom h (S.atom k) = k
    atom h _ = h
    var-index : ∀ {n} → Fin n → S.Code n → Fin n
    var-index i (S.var j) = j
    var-index i _ = i
    domain-rank codomain-rank : ∀ {n} → S.Code n → Nat
    domain-rank (S.application a b D E f x) = a
    domain-rank _ = zero
    codomain-rank (S.application a b D E f x) = b
    codomain-rank _ = zero
    domain family function argument : ∀ {n} → S.Code n → S.Code n
    domain (S.application a b D E f x) = D
    domain _ = S.universe zero
    family (S.application a b D E f x) = E
    family _ = S.universe zero
    function (S.application a b D E f x) = f
    function _ = S.universe zero
    argument (S.application a b D E f x) = x
    argument _ = S.universe zero

  -- Match the two derivations at independent code indices, then use explicit
  -- constructor projections. This also computes on transported witnesses.
  along : ∀ {n} {Γ : S.Context n} {c d : S.Code n} {u v : C.Tm (S.world Γ)}
    → S.Realizes Γ c u → S.Realizes Γ d v → c ≡ d → u ≡ v
  along (S.universe-code i) (S.universe-code j) p = cong C.univ (cong label p)
  along (S.atom-code h) (S.atom-code k) p = cong (λ h → C.subTm (closed h) C.eps) (cong (atom h) p)
  along {Γ = Γ} (S.variable-code i) (S.variable-code j) p = cong (S.environment Γ) (cong (var-index i) p)
  along (S.application-code a b {A′ = D} {B′ = E} {f′ = f} {x′ = x}
      rD rE rf rx pD pE pf px)
    (S.application-code a′ b′ {A′ = D′} {B′ = E′} {f′ = f′} {x′ = x′}
      rD′ rE′ rf′ rx′ pD′ pE′ pf′ px′) p =
    Application.equal a b a′ b′ D E f x D′ E′ f′ x′ pD pE pf px pD′ pE′ pf′ px′
      (cong domain-rank p) (cong codomain-rank p)
      (along rD rD′ (cong domain p)) (along rE rE′ (cong family p))
      (along rf rf′ (cong function p)) (along rx rx′ (cong argument p))
  along (S.universe-code _) (S.atom-code _) p = rec (true≢false (cong is-universe p))
  along (S.universe-code _) (S.variable-code _) p = rec (true≢false (cong is-universe p))
  along (S.universe-code _) (S.application-code _ _ _ _ _ _ _ _ _ _) p = rec (true≢false (cong is-universe p))
  along (S.atom-code _) (S.universe-code _) p = rec (true≢false (cong is-atom p))
  along (S.atom-code _) (S.variable-code _) p = rec (true≢false (cong is-atom p))
  along (S.atom-code _) (S.application-code _ _ _ _ _ _ _ _ _ _) p = rec (true≢false (cong is-atom p))
  along (S.variable-code _) (S.universe-code _) p = rec (true≢false (cong is-var p))
  along (S.variable-code _) (S.atom-code _) p = rec (true≢false (cong is-var p))
  along (S.variable-code _) (S.application-code _ _ _ _ _ _ _ _ _ _) p = rec (true≢false (cong is-var p))
  along (S.application-code _ _ _ _ _ _ _ _ _ _) (S.universe-code _) p = rec (false≢true (cong is-universe p))
  along (S.application-code _ _ _ _ _ _ _ _ _ _) (S.atom-code _) p = rec (false≢true (cong is-atom p))
  along (S.application-code _ _ _ _ _ _ _ _ _ _) (S.variable-code _) p = rec (false≢true (cong is-var p))

  unique : ∀ {n} {Γ : S.Context n} {code : S.Code n} {u v : C.Tm (S.world Γ)}
    → S.Realizes Γ code u → S.Realizes Γ code v → u ≡ v
  unique p q = along p q refl

module Catalogue = For A.CatalogueAtom A.catalogue-closed
