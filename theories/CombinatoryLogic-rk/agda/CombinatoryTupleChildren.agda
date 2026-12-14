{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryTupleChildren where

-- Contractibility of redundant literal tuple children. The source terms,
-- guards, tuple computation and decoder equations are unchanged.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (isProp)
import StrongCombinatory as C
import CatalogueStages as St
import CatalogueBasis as B
import FiniteSyntax as F
private module T = C.Catalogue

term-exact : ∀ {Γ} {t u : C.Tm Γ} → T.TermExact t u → u ≡ t
term-exact T.term-exact = refl
term-canonical : ∀ {Γ} {t : C.Tm Γ} (c : T.TermChild t) → c ≡ T.term-child t T.term-exact
term-canonical (T.term-child u T.term-exact) = refl
term-prop : ∀ {Γ} {t : C.Tm Γ} → isProp (T.TermChild t)
term-prop p q = term-canonical p ∙ sym (term-canonical q)

ap-exact : ∀ {Γ} {f x : C.Tm Γ} {d d′ : C.Ap f x}
  → T.ApExact d d′ → d′ ≡ d
ap-exact T.ap-exact = refl
ap-canonical : ∀ {Γ} {f x : C.Tm Γ} {d : C.Ap f x}
  (c : T.ApChild d) → c ≡ T.ap-child d T.ap-exact
ap-canonical (T.ap-child d′ T.ap-exact) = refl
ap-prop : ∀ {Γ} {f x : C.Tm Γ} {d : C.Ap f x} → isProp (T.ApChild d)
ap-prop p q = ap-canonical p ∙ sym (ap-canonical q)

canonical : ∀ {Γ Δ n} {rs : St.Ranks n} (ts : T.Telescope Δ rs)
  (σ : C.Sub Γ (T.end ts)) (h : C.Tm Γ) (ds : T.TupleSpine ts σ h)
  (χ : T.TupleChildren ts σ h ds) → χ ≡ T.tuple-children ts σ h ds
canonical T.done σ h ds (T.packChildren c) = cong T.packChildren (term-canonical c)
canonical (T.step A ts) σ h (d , ds) (T.packChildren (ch , cx , cd , tail)) =
  cong T.packChildren (cong₂ _,_ (term-canonical ch)
    (cong₂ _,_ (term-canonical cx)
      (cong₂ _,_ (ap-canonical cd) (canonical ts σ (C.runAp d) ds tail))))

children-prop : ∀ {Γ Δ n} {rs : St.Ranks n} (ts : T.Telescope Δ rs)
  (σ : C.Sub Γ (T.end ts)) (h : C.Tm Γ) (ds : T.TupleSpine ts σ h)
  → isProp (T.TupleChildren ts σ h ds)
children-prop ts σ h ds p q = canonical ts σ h ds p ∙ sym (canonical ts σ h ds q)

module Full {Γ : C.Con} (h : B.Atom) (g : C.ClassifierGuard h)
  (e : F.Fin (suc (St.arity h))) (σ : C.FullTuple h g e Γ) (ds : C.FullArgs h g e σ) where
  telescope = T.prefix (T.fixed h g) e
  head : C.Tm Γ
  head = C.subTm (C.exposure (St.full h e) g) C.eps
  rank = St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e
  agrees : (t : C.Tm Γ) (p : C.tyOf t ≡ (zero , C.U rank))
    (D : C.Ty Γ rank) (c : C.FullTarget h g e σ ds t D)
    (θ : C.Con) (cθ : C.FullContext h g e θ) (χ : T.TupleChildren telescope σ head ds)
    → C.decode-exposure-full-traced h g e σ ds t p D c θ cθ χ
      ≡ C.decode-exposure-full-contextual h g e σ ds t p D c θ cθ
  agrees t p D c θ cθ χ = C.setTy _ _ _ _

module Sort {Γ : C.Con} (h : B.Atom) (g : C.ClassifierGuard h)
  (k : F.Fin (suc (St.arity h))) (e : F.Fin (suc (St.index k))) (d : Nat)
  (σ : C.SortTuple h g k e Γ) (ds : C.SortArgs h g k e d σ) where
  telescope = T.prefix (T.prefix (T.fixed h g) k) e
  head : C.Tm Γ
  head = C.subTm (C.exposure (St.sort-tail h k e d) g) C.eps
  rank = St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e
  agrees : (t : C.Tm Γ) (p : C.tyOf t ≡ (zero , C.U rank))
    (D : C.Ty Γ rank) (c : C.SortTarget h g k e d σ ds t D)
    (θ : C.Con) (cθ : C.SortContext h g k e θ) (χ : T.TupleChildren telescope σ head ds)
    → C.decode-exposure-sort-traced h g k e d σ ds t p D c θ cθ χ
      ≡ C.decode-exposure-sort-contextual h g k e d σ ds t p D c θ cθ
  agrees t p D c θ cθ χ = C.setTy _ _ _ _

module Domain {Γ : C.Con} (h : B.Atom) (g : C.ClassifierGuard h)
  (j : F.Fin (St.arity h)) (e : F.Fin (suc (St.index j)))
  (σ : C.DomainTuple h g j e Γ) (ds : C.DomainArgs h g j e σ) where
  telescope = T.prefix (T.domain-telescope (T.fixed h g) j) e
  head : C.Tm Γ
  head = C.subTm (C.exposure (St.domain-prefix h j e) g) C.eps
  rank = St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j)
    (St.domain-rank (St.domain-ranks h) j) e
  agrees : (t : C.Tm Γ) (p : C.tyOf t ≡ (zero , C.U rank))
    (D : C.Ty Γ rank) (c : C.DomainTarget h g j e σ ds t D)
    (θ : C.Con) (cθ : C.DomainContext h g j e θ) (χ : T.TupleChildren telescope σ head ds)
    → C.decode-exposure-domain-traced h g j e σ ds t p D c θ cθ χ
      ≡ C.decode-exposure-domain-contextual h g j e σ ds t p D c θ cθ
  agrees t p D c θ cθ χ = C.setTy _ _ _ _
