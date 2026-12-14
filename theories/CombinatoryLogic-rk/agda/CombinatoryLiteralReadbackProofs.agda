{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryLiteralReadbackProofs where

-- Proof-only bridge from the already checked canonical image certificates.
open import PTSPrelude
open import FiniteSyntax using (Fin; fsuc)
import CombinatoryLiteralReadback as L
import CombinatoryLiteralPatterns as P
import CombinatoryAnnotatedCode as A
import CombinatoryRawBracket as Raw
import CombinatoryCanonicalCatalogue as Catalogue
import CombinatoryCanonicalCatalogueProofs as CatalogueProofs
import DependentBracketImages as I
import DependentStrongImages as S
import DependentCombinatoryMachine as M
import NativeTyping as N
import BoundedReduction as R
private module T = A.Syntax A.CatalogueAtom
private variable m n : Nat

literal : I.Code n → P.Code n
literal (I.atom (M.universe r)) = P.universe r
literal (I.atom (M.k a b)) = P.atom (A.base (A.K a b))
literal (I.atom (M.p a b)) = P.atom (A.base (A.P a b))
literal (I.atom (M.s a b c)) = P.atom (A.base (A.S a b c))
literal (I.identity-atom a) = P.atom (A.I1 a)
literal (I.i6 a b) = P.atom (A.I6 a b)
literal (I.i7 a b) = P.atom (A.I7 a b)
literal (I.p3 a b c) = P.atom (A.P3 a b c)
literal (I.classifier-atom h) = P.atom (A.classifier h)
literal (I.stage-atom s) = P.atom (A.stage s)
literal (I.var i) = P.var i
literal (f I.· x) = literal f P.· literal x

rename : (ρ : Fin m → Fin n) (t : I.Code m) → literal (I.rename ρ t) ≡ P.rename ρ (literal t)
rename ρ (I.atom (M.universe r)) = refl
rename ρ (I.atom (M.k a b)) = refl
rename ρ (I.atom (M.p a b)) = refl
rename ρ (I.atom (M.s a b c)) = refl
rename ρ (I.identity-atom a) = refl
rename ρ (I.i6 a b) = refl
rename ρ (I.i7 a b) = refl
rename ρ (I.p3 a b c) = refl
rename ρ (I.classifier-atom h) = refl
rename ρ (I.stage-atom s) = refl
rename ρ (I.var i) = refl
rename ρ (f I.· x) = cong₂ P._·_ (rename ρ f) (rename ρ x)

atom : (h : A.CatalogueAtom) → literal (Raw.atom-code {n} h) ≡ P.atom h
atom (A.base (A.K a b)) = refl
atom (A.base (A.P a b)) = refl
atom (A.base (A.S a b c)) = refl
atom (A.classifier h) = refl
atom (A.stage s) = refl
atom (A.I1 a) = refl
atom (A.I6 a b) = refl
atom (A.I7 a b) = refl
atom (A.P3 a b c) = refl

erase : (t : T.Code n) → literal (Raw.erase t) ≡ P.erase t
erase (T.universe i) = refl
erase (T.atom h) = atom h
erase (T.var i) = refl
erase (T.application a b D E f x) = cong₂ P._·_ (erase f) (erase x)

image : {A f : I.Code n} {b : I.Code (suc n)} → I.Image A f b
  → P.Image (literal A) (literal f) (literal b)
image (I.identity a) = P.identity a
image {A = A} (I.constant r a T t) = subst
  (P.Image (literal A) (P.atom (A.base (A.K r a)) P.· literal T P.· literal A P.· literal t))
  (sym (rename fsuc t)) (P.constant r a (literal T) (literal t))
image (I.application a b c B C p q) = P.application a b c (literal B) (literal C) (image p) (image q)

mutual
  strong-shape : {t : I.Code n} → S.Strong t → L.Shape n
  strong-shape (S.universe r) = L.universe r
  strong-shape (S.neutral p) = neutral-shape p
  strong-shape (S.function im D b) = L.function (strong-shape D) (strong-shape b)
  strong-shape (S.product a r im D b) = L.product (strong-shape D) (strong-shape b)
  neutral-shape : {t : I.Code n} → S.Neutral t → L.Shape n
  neutral-shape (S.free i) = L.variable-term i
  neutral-shape (S.application f x) = L.application (neutral-shape f) (strong-shape x)

mutual
  strong : {t : I.Code n} (p : S.Strong t) → L.Reads (literal t) (strong-shape p)
  strong (S.universe r) = L.universe r
  strong (S.neutral p) = neutral p
  strong (S.function im D b) = L.function (image im) (strong D) (strong b)
  strong (S.product a r im D b) = L.product a r (image im) (strong D) (strong b)
  neutral : {t : I.Code n} (p : S.Neutral t) → L.Reads (literal t) (neutral-shape p)
  neutral (S.free i) = L.variable-term i
  neutral (S.application f x) = L.application (neutral f) (strong x)

native : L.Shape n → N.Term n
native (L.universe r) = R.U r
native (L.variable-term i) = R.var i
native (L.application f x) = R.app (native f) (native x)
native (L.function A b) = R.lam (native A) (native b)
native (L.product A B) = R.pi (native A) (native B)

mutual
  native-strong : {t : I.Code n} (p : S.Strong t) → native (strong-shape p) ≡ S.readback p
  native-strong (S.universe r) = refl
  native-strong (S.neutral p) = native-neutral p
  native-strong (S.function im D b) = cong₂ R.lam (native-strong D) (native-strong b)
  native-strong (S.product a r im D b) = cong₂ R.pi (native-strong D) (native-strong b)
  native-neutral : {t : I.Code n} (p : S.Neutral t) → native (neutral-shape p) ≡ S.read-neutral p
  native-neutral (S.free i) = refl
  native-neutral (S.application f x) = cong₂ R.app (native-neutral f) (native-strong x)

head-shape : A.CatalogueAtom → L.Shape zero
head-shape h = strong-shape (CatalogueProofs.strong h)
head : (h : A.CatalogueAtom) → L.Reads (P.erase (Catalogue.canonical h)) (head-shape h)
head h = subst (λ t → L.Reads t (head-shape h)) (erase (Catalogue.canonical h)) (strong (CatalogueProofs.strong h))

shape-of : N.Term n → L.Shape n
shape-of (R.U r) = L.universe r
shape-of (R.var i) = L.variable-term i
shape-of (R.app f x) = L.application (shape-of f) (shape-of x)
shape-of (R.lam A b) = L.function (shape-of A) (shape-of b)
shape-of (R.pi A B) = L.product (shape-of A) (shape-of B)

shape-native : (t : L.Shape n) → shape-of (native t) ≡ t
shape-native (L.universe r) = refl
shape-native (L.variable-term i) = refl
shape-native (L.application f x) = cong₂ L.application (shape-native f) (shape-native x)
shape-native (L.function A b) = cong₂ L.function (shape-native A) (shape-native b)
shape-native (L.product A B) = cong₂ L.product (shape-native A) (shape-native B)

native-injective : {t u : L.Shape n} → native t ≡ native u → t ≡ u
native-injective {t = t} {u = u} p = sym (shape-native t) ∙ cong shape-of p ∙ shape-native u

import CombinatoryCanonicalAtomsProofs as AP
import CombinatoryCanonicalStagesProofs as SP

head-exact : (h : A.CatalogueAtom) → native (head-shape h) ≡ I.expand (Raw.atom-code {zero} h)
head-exact (A.base (A.K a b)) = native-strong (CatalogueProofs.strong (A.base (A.K a b)))
  ∙ AP.Built.ConstantImage.exact AP.actual a b
head-exact (A.base (A.P a b)) = native-strong (CatalogueProofs.strong (A.base (A.P a b)))
  ∙ AP.Built.ProductImage.exact AP.actual a b
head-exact (A.base (A.S a b c)) = native-strong (CatalogueProofs.strong (A.base (A.S a b c)))
  ∙ AP.Built.DistributionImage.exact AP.actual a b c
head-exact (A.classifier h) = native-strong (CatalogueProofs.strong (A.classifier h))
  ∙ SP.Built.classifier-readback AP.actual h
head-exact (A.stage s) = native-strong (CatalogueProofs.strong (A.stage s))
  ∙ SP.Built.stage-readback AP.actual s
head-exact (A.I1 a) = native-strong (CatalogueProofs.strong (A.I1 a))
  ∙ AP.Built.IdentityImage.exact AP.actual a
head-exact (A.I6 a b) = native-strong (CatalogueProofs.strong (A.I6 a b))
  ∙ AP.Built.SortProductImage.exact AP.actual a b
head-exact (A.I7 a b) = native-strong (CatalogueProofs.strong (A.I7 a b))
  ∙ AP.Built.SortLambdaImage.exact AP.actual a b
head-exact (A.P3 a b c) = native-strong (CatalogueProofs.strong (A.P3 a b c))
  ∙ AP.Built.ProductFamilyImage.exact AP.actual a b c
