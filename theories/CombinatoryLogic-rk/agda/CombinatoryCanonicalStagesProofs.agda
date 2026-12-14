{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCanonicalStagesProofs where

-- Normality and exact native readback of the finite source stage programs.
-- Native telescopes occur only in the proof. The computational implementation
-- receives no native syntax, derivation, or assumed normalization function.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Sigma.Base using (_×_)
import CatalogueBasis as B
import CatalogueStages as St
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
import CombinatoryCanonicalAtomsProofs as AP
import CombinatoryCanonicalStages as Template
import CombinatoryRawBracket as Raw
import DependentBracketImages as I
import DependentStrongImages as S
import NativeCatalogueTelescope as Native
import NativeCatalogueAtoms as Catalogue
import BoundedReduction as R
private module T = A.Syntax A.CatalogueAtom
open Template using (Telescope; end; bind; cut; domain-telescope)
private variable n k r : Nat

Normal : {rs : St.Ranks k} → Telescope n rs r → Set
Normal (end t) = S.Strong (Raw.erase t)
Normal (bind D ts) = S.Strong (Raw.erase D) × Normal ts

read-telescope : {rs : St.Ranks k} (ts : Telescope n rs r) → Normal ts → Native.Telescope n rs r
read-telescope (end t) nt = Native.end (S.readback nt)
read-telescope (bind D ts) (nD , nts) = Native.bind (S.readback nD) (read-telescope ts nts)

cut-normal : {rs : St.Ranks k} (ts : Telescope n rs r) → Normal ts
  → (e : Fin (suc k)) (d : Nat) → Normal (cut ts e d)
cut-normal {r = r} (end t) nt e d = St.fin-cases (λ e → Normal (cut (end {r = r} t) e d)) e (S.universe d) (λ ())
cut-normal {rs = a St.∷ rs} (bind D ts) (nD , nts) e d = St.fin-cases
  (λ e → Normal (cut (bind {a = a} D ts) e d)) e (S.universe d)
  (λ q → nD , cut-normal ts nts q d)

read-cut : {rs : St.Ranks k} (ts : Telescope n rs r) (nt : Normal ts)
  (e : Fin (suc k)) (d : Nat)
  → read-telescope (cut ts e d) (cut-normal ts nt e d) ≡ Native.cut (read-telescope ts nt) e d
read-cut {r = r} (end t) nt e d = St.fin-cases
  (λ e → read-telescope (cut (end {r = r} t) e d) (cut-normal (end {r = r} t) nt e d)
    ≡ Native.cut (read-telescope (end {r = r} t) nt) e d) e refl (λ ())
read-cut {rs = a St.∷ rs} (bind D ts) (nD , nts) e d = St.fin-cases
  (λ e → read-telescope (cut (bind {a = a} D ts) e d) (cut-normal (bind D ts) (nD , nts) e d)
    ≡ Native.cut (read-telescope (bind D ts) (nD , nts)) e d) e refl
  (λ q → cong (Native.bind (S.readback nD)) (read-cut ts nts q d))

domain-normal : {rs : St.Ranks k} (ts : Telescope n rs r) → Normal ts
  → (j : Fin k) → Normal (domain-telescope ts j)
domain-normal (end t) nt ()
domain-normal {rs = a St.∷ rs} (bind D ts) (nD , nts) j = St.fin-cases
  (λ j → Normal (domain-telescope (bind {a = a} D ts) j)) j nD
  (λ q → nD , domain-normal ts nts q)

read-domain : {rs : St.Ranks k} (ts : Telescope n rs r) (nt : Normal ts) (j : Fin k)
  → read-telescope (domain-telescope ts j) (domain-normal ts nt j) ≡ Native.domain-telescope (read-telescope ts nt) j
read-domain (end t) nt ()
read-domain {rs = a St.∷ rs} (bind D ts) (nD , nts) j = St.fin-cases
  (λ j → read-telescope (domain-telescope (bind {a = a} D ts) j) (domain-normal (bind D ts) (nD , nts) j)
    ≡ Native.domain-telescope (read-telescope (bind D ts) (nD , nts)) j) j refl
  (λ q → cong (Native.bind (S.readback nD)) (read-domain ts nts q))

module Built (builder : AP.Builder) where
  open AP.Builder builder
  private
    module Codes = Template.WithBuilder build make-product
    module AtomCodes = Atom.WithBuilder build make-product
    module AtomProofs = AP.Built builder

  term-normal : {rs : St.Ranks k} (Γ : C.Context n) (ts : Telescope n rs r)
    → Normal ts → S.Strong (Raw.erase (Codes.term Γ ts))
  term-normal Γ (end t) nt = nt
  term-normal {r = r} {rs = a St.∷ rs} Γ (bind D ts) (nD , nts) =
    product-normal Γ a (St.product-rank rs r) D (Codes.term (Atom.extend Γ a D) ts)
      nD (term-normal (Atom.extend Γ a D) ts nts)

  term-readback : {rs : St.Ranks k} (Γ : C.Context n) (ts : Telescope n rs r) (nt : Normal ts)
    → S.readback (term-normal Γ ts nt) ≡ Native.term (read-telescope ts nt)
  term-readback Γ (end t) nt = refl
  term-readback {r = r} {rs = a St.∷ rs} Γ (bind D ts) (nD , nts) =
    product-readback Γ a (St.product-rank rs r) D (Codes.term (Atom.extend Γ a D) ts) _ _
    ∙ cong (R.pi (S.readback nD)) (term-readback (Atom.extend Γ a D) ts nts)

  exposed-normal : {rs : St.Ranks k} (Γ : C.Context n) (ts : Telescope n rs r)
    → Normal ts → (e : Fin (suc k)) → S.Strong (Raw.erase (Codes.exposed Γ ts e))
  exposed-normal Γ (end t) nt e = nt
  exposed-normal {rs = a St.∷ rs} Γ (bind D ts) (nD , nts) e = St.fin-cases
    (λ e → S.Strong (Raw.erase (Codes.exposed Γ (bind {a = a} D ts) e))) e
    (term-normal Γ (bind D ts) (nD , nts))
    (λ q → normal Γ a D (Codes.exposed (Atom.extend Γ a D) ts q)
      nD (exposed-normal (Atom.extend Γ a D) ts nts q))

  exposed-readback : {rs : St.Ranks k} (Γ : C.Context n) (ts : Telescope n rs r) (nt : Normal ts)
    (e : Fin (suc k)) → S.readback (exposed-normal Γ ts nt e) ≡ Native.exposed (read-telescope ts nt) e
  exposed-readback Γ (end t) nt e = refl
  exposed-readback {rs = a St.∷ rs} Γ (bind D ts) (nD , nts) e = St.fin-cases
    (λ e → S.readback (exposed-normal Γ (bind {a = a} D ts) (nD , nts) e)
      ≡ Native.exposed (read-telescope (bind {a = a} D ts) (nD , nts)) e) e
    (term-readback Γ (bind {a = a} D ts) (nD , nts))
    (λ q → readback Γ a D (Codes.exposed (Atom.extend Γ a D) ts q) _ _
      ∙ cong (R.lam (S.readback nD)) (exposed-readback (Atom.extend Γ a D) ts nts q))

  fixed-normal : (h : B.Atom) → Normal (Codes.fixed h)
  fixed-normal (B.K a b) = S.universe a , S.universe b ,
    S.neutral (S.free (fsuc fzero)) , S.neutral (S.free (fsuc fzero)) ,
    S.neutral (S.free (fsuc (fsuc (fsuc fzero))))
  fixed-normal (B.P a b) = S.universe a , AtomProofs.ProductImage.F-strong a b , S.universe (max (suc a) b)
  fixed-normal (B.S a b c) = S.universe a , D.Btype-strong , D.Ctype-strong , D.Ftype-strong , D.Gtype-strong ,
    S.neutral (S.free (fsuc (fsuc (fsuc (fsuc fzero))))) ,
    S.neutral (S.application (S.application (S.free (fsuc (fsuc (fsuc fzero)))) (S.neutral (S.free fzero)))
      (S.neutral (S.application (S.free (fsuc fzero)) (S.neutral (S.free fzero)))))
    where module D = AtomProofs.DistributionImage a b c
  fixed-normal (B.I1 a) = S.universe a , S.neutral (S.free fzero) , S.neutral (S.free (fsuc fzero))
  fixed-normal (B.I6 a b) = S.universe a , S.universe (suc a)
  fixed-normal (B.I7 a b) = S.universe a , S.neutral (S.free fzero) , S.universe zero
  fixed-normal (B.P3 a b c) = S.universe a , S.universe (suc (suc a))

  read-fixed : (h : B.Atom) → read-telescope (Codes.fixed h) (fixed-normal h) ≡ Native.fixed h
  read-fixed (B.K a b) = refl
  read-fixed (B.P a b) = cong (Native.bind (R.U a))
    (cong₂ Native.bind
      (product-readback (AtomCodes.Product.Γ₁ a b) a zero (T.var fzero) (T.universe b) _ _) refl)
  read-fixed (B.S a b c) = cong (Native.bind (R.U a))
    (cong₂ Native.bind D.Btype-exact (cong₂ Native.bind D.Ctype-exact
      (cong₂ Native.bind D.Ftype-exact (cong₂ Native.bind D.Gtype-exact refl))))
    where module D = AtomProofs.DistributionImage a b c
  read-fixed (B.I1 a) = refl
  read-fixed (B.I6 a b) = refl
  read-fixed (B.I7 a b) = refl
  read-fixed (B.P3 a b c) = refl

  classifier-strong : (h : B.Atom) → S.Strong (Raw.erase (Codes.classifier h))
  classifier-strong h = term-normal Atom.empty (Codes.fixed h) (fixed-normal h)

  classifier-readback : (h : B.Atom) → S.readback (classifier-strong h) ≡ Catalogue.classifier h
  classifier-readback h = term-readback Atom.empty (Codes.fixed h) (fixed-normal h)
    ∙ cong Native.term (read-fixed h) ∙ Native.fixed-exact h

  classifier-forward : (h : B.Atom) → R.Steps (I.expand (Raw.erase (Codes.classifier h))) (Catalogue.classifier h)
  classifier-forward h = subst (R.Steps _) (classifier-readback h) (S.readback-sound (classifier-strong h))

  stage-strong : (s : St.Scheme) → S.Strong (Raw.erase (Codes.stage s))
  stage-strong (St.full h e) = exposed-normal Atom.empty (Codes.fixed h) (fixed-normal h) e
  stage-strong (St.sort-tail h k e d) = exposed-normal Atom.empty (cut (Codes.fixed h) k d)
    (cut-normal (Codes.fixed h) (fixed-normal h) k d) e
  stage-strong (St.domain-prefix h j e) = exposed-normal Atom.empty (domain-telescope (Codes.fixed h) j)
    (domain-normal (Codes.fixed h) (fixed-normal h) j) e

  stage-readback : (s : St.Scheme) → S.readback (stage-strong s) ≡ Native.subject s
  stage-readback (St.full h e) = exposed-readback Atom.empty (Codes.fixed h) (fixed-normal h) e
    ∙ cong (λ ts → Native.exposed ts e) (read-fixed h)
  stage-readback (St.sort-tail h k e d) = exposed-readback Atom.empty (cut (Codes.fixed h) k d)
      (cut-normal (Codes.fixed h) (fixed-normal h) k d) e
    ∙ cong (λ ts → Native.exposed ts e) (read-cut (Codes.fixed h) (fixed-normal h) k d
      ∙ cong (λ ts → Native.cut ts k d) (read-fixed h))
  stage-readback (St.domain-prefix h j e) = exposed-readback Atom.empty (domain-telescope (Codes.fixed h) j)
      (domain-normal (Codes.fixed h) (fixed-normal h) j) e
    ∙ cong (λ ts → Native.exposed ts e) (read-domain (Codes.fixed h) (fixed-normal h) j
      ∙ cong (λ ts → Native.domain-telescope ts j) (read-fixed h))

  stage-forward : (s : St.Scheme) → R.Steps (I.expand (Raw.erase (Codes.stage s))) (Native.subject s)
  stage-forward s = subst (R.Steps _) (stage-readback s) (S.readback-sound (stage-strong s))

-- Inferred certificate types instantiate the proven actual compiler once.
classifier-strong = Built.classifier-strong AP.actual
classifier-forward = Built.classifier-forward AP.actual
stage-strong = Built.stage-strong AP.actual
stage-forward = Built.stage-forward AP.actual
