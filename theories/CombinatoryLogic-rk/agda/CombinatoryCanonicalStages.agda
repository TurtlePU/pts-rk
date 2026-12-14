{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCanonicalStages where

-- Fixed catalogue telescope metadata, assembled from annotated source codes.
-- This is a finite atom-template table, not a native-term quotation function.
-- Folding it produces only binder-free annotated code; temporary binders are
-- finite telescope positions and are eliminated by the checked compiler.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueBasis as B
import CatalogueStages as St
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
private module T = A.Syntax A.CatalogueAtom
private variable n k r : Nat

data Telescope (n : Nat) : ∀ {k} → St.Ranks k → Nat → Set where
  end : ∀ {r} → T.Code n → Telescope n St.[] r
  bind : ∀ {k a r} {rs : St.Ranks k} → T.Code n → Telescope (suc n) rs r
    → Telescope n (a St.∷ rs) r

cut : {rs : St.Ranks k} → Telescope n rs r → (j : Fin (suc k)) → Nat → Telescope n (St.take-ranks rs j) zero
cut (end t) j d = St.fin-cases (λ j → Telescope _ (St.take-ranks St.[] j) zero) j (end (T.universe d)) (λ ())
cut {rs = a St.∷ rs} (bind D ts) j d = St.fin-cases
  (λ j → Telescope _ (St.take-ranks (a St.∷ rs) j) zero) j
  (end (T.universe d)) (λ q → bind D (cut ts q d))

domain-telescope : {rs : St.Ranks k} → Telescope n rs r → (j : Fin k)
  → Telescope n (St.domain-prefix-ranks rs j) (St.domain-rank rs j)
domain-telescope (end t) ()
domain-telescope {rs = a St.∷ rs} (bind D ts) j = St.fin-cases
  (λ j → Telescope _ (St.domain-prefix-ranks (a St.∷ rs) j) (St.domain-rank (a St.∷ rs) j)) j
  (end D) (λ q → bind D (domain-telescope ts q))

module WithBuilder (build : Atom.FunctionBuilder) (make-product : Atom.ProductBuilder) where
  private module Codes = Atom.WithBuilder build make-product

  term : {rs : St.Ranks k} → C.Context n → Telescope n rs r → T.Code n
  term Γ (end t) = t
  term {r = r} {rs = a St.∷ rs} Γ (bind D ts) =
    make-product Γ a (St.product-rank rs r) D (term (Atom.extend Γ a D) ts)

  exposed : {rs : St.Ranks k} → C.Context n → Telescope n rs r → Fin (suc k) → T.Code n
  exposed Γ (end t) e = t
  exposed {rs = a St.∷ rs} Γ (bind D ts) e = St.fin-cases (λ _ → T.Code _) e
    (term Γ (bind {a = a} D ts))
    (λ q → build Γ a D (exposed (Atom.extend Γ a D) ts q))

  private
    v0 : T.Code (suc n)
    v0 = T.var fzero
    v1 : T.Code (suc (suc n))
    v1 = T.var (fsuc fzero)
    v3 : T.Code (suc (suc (suc (suc n))))
    v3 = T.var (fsuc (fsuc (fsuc fzero)))
    v4 : T.Code (suc (suc (suc (suc (suc n)))))
    v4 = T.var (fsuc (fsuc (fsuc (fsuc fzero))))

  fixed : (h : B.Atom) → Telescope zero (St.domain-ranks h) (St.tail-rank h)
  fixed (B.K a b) = bind (T.universe a) (bind (T.universe b) (bind v1 (bind v1 (end v3))))
  fixed (B.P a b) = bind (T.universe a) (bind (Codes.Product.F a b) (end (T.universe (max (suc a) b))))
  fixed (B.S a b c) = bind (T.universe a)
    (bind D.Btype (bind D.Ctype (bind D.Ftype (bind D.Gtype (bind v4
      (end (Codes.type-app D.Γ₆ b c D.Bx D.Cx D.gx)))))))
    where module D = Codes.Distribution a b c
  fixed (B.I1 a) = bind (T.universe a) (bind v0 (end v1))
  fixed (B.I6 a b) = bind (T.universe a) (end (T.universe (suc a)))
  fixed (B.I7 a b) = bind (T.universe a) (bind v0 (end (T.universe zero)))
  fixed (B.P3 a b c) = bind (T.universe a) (end (T.universe (suc (suc a))))

  classifier : B.Atom → T.Code zero
  classifier h = term Atom.empty (fixed h)

  stage : St.Scheme → T.Code zero
  stage (St.full h e) = exposed Atom.empty (fixed h) e
  stage (St.sort-tail h k e d) = exposed Atom.empty (cut (fixed h) k d) e
  stage (St.domain-prefix h j e) = exposed Atom.empty (domain-telescope (fixed h) j) e

classifier : B.Atom → T.Code zero
classifier = WithBuilder.classifier C.compile-fixed Atom.product

stage : St.Scheme → T.Code zero
stage = WithBuilder.stage C.compile-fixed Atom.product
