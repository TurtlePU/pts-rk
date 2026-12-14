{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalCatalogueCertificates where

-- The intrinsic atom programs may choose different generated metadata from
-- the older templates. Both represent the same fixed ORIGINAL term, so strong
-- source reflection proves their equality without expanding generated trees.
open import PTSPrelude
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atoms
import CombinatoryCanonicalMetadata as Canon
import CombinatoryCanonicalInputs as Normal
import CombinatoryCanonicalCatalogue as Old
import CombinatoryCanonicalCatalogueProofs as OldProof
import CombinatoryNormalAlgebra as N
import CombinatoryNormalCatalogue as Catalogue
import CombinatoryRawBracket as Raw
import CombinatorySourceEquality as E
import DependentStrongEquality as Base
import DependentBracketImages as I
import DependentStrongImages as S
import NativeTyping as Native
import NativeConfluence as Confluence
import BoundedReduction as R
private module T = A.Syntax A.CatalogueAtom

private
  closed-rename : (t : I.Code zero) → I.rename (λ ()) t ≡ t
  closed-rename (I.atom _) = refl
  closed-rename (I.identity-atom _) = refl
  closed-rename (I.i6 _ _) = refl
  closed-rename (I.i7 _ _) = refl
  closed-rename (I.p3 _ _ _) = refl
  closed-rename (I.classifier-atom _) = refl
  closed-rename (I.stage-atom _) = refl
  closed-rename (I.var ())
  closed-rename (I._·_ f x) = cong₂ I._·_ (closed-rename f) (closed-rename x)

module Certified {r : Nat} {D : N.Type Native.empty Atoms.empty r}
  (h : A.CatalogueAtom) (t : N.Term D)
  (exact : N.read-term t ≡ I.expand (Raw.atom-code h)) where
  -- The code projection discards certificates and never examines a proof.
  code : T.Code zero
  code = N.Term.code t
  canonical = N.TermEvidence.canonical (N.Term.evidence t)
  proper = N.TermEvidence.proper (N.Term.evidence t)
  typed = N.TermEvidence.typed (N.Term.evidence t)
  strong = Normal.strong (Canon.normal canonical)
  forward : R.Steps (I.expand (Raw.erase code)) (I.expand (Raw.atom-code h))
  forward = subst (R.Steps (I.expand (Raw.erase code))) exact (S.readback-sound strong)
  source : E._≈_ (Raw.atom-code h) (Raw.erase code)
  source = E.trans≈ (E.reconstruction h)
    (E.trans≈ (subst (E._≈_ (I.rename (λ ()) (Raw.erase (Old.canonical h)))) (closed-rename (Raw.erase (Old.canonical h))) E.refl≈)
      (E.basic (Base.strong-complete (OldProof.strong h) strong
        (Native.beta-trans (Confluence.steps-beta (OldProof.forward h))
          (Native.beta-sym (Confluence.steps-beta forward))))))

module Identity (a : Nat) = Certified (A.I1 a) (Catalogue.Identity.term a) (Catalogue.Identity.read-agrees a)
module Constant (a b : Nat) = Certified (A.base (A.K a b)) (Catalogue.Constant.term a b) (Catalogue.Constant.read-agrees a b)
module SortProduct (a b : Nat) = Certified (A.I6 a b) (Catalogue.SortProduct.term a b) (Catalogue.SortProduct.read-agrees a b)
module SortLambda (a b : Nat) = Certified (A.I7 a b) (Catalogue.SortLambda.term a b) (Catalogue.SortLambda.read-agrees a b)
module ProductFamily (a b c : Nat) = Certified (A.P3 a b c) (Catalogue.ProductFamily.term a b c) (Catalogue.ProductFamily.read-agrees a b c)
module Product (a b : Nat) = Certified (A.base (A.P a b)) (Catalogue.Product.term a b) (Catalogue.Product.read-agrees a b)
