{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryProductExpansion where

-- Exact untyped original beta laws for the actual annotated product programs.
-- No typing, source interpretation or normalization premise enters these laws.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import CatalogueBasis as Basis
import CombinatoryAnnotatedCode as Ann
import CombinatoryAnnotatedBracket as Bracket
import CombinatoryAnnotatedBracketProofs as BracketProof
import CombinatoryCanonicalAtoms as Programs
import CombinatoryPrefixReannotation as Prefix
import CombinatoryPrefixReannotationErasure as Erasure
import CombinatoryRawBracket as Code
import CombinatoryNativeAnnotations as Expand
import DependentBracketImages as Image
import DependentCombinatoryReadback as Readback
import NativeTyping as Native
import NativeAlgebra as Algebra
import NativeInversion as Inversion
import NativeConfluence as Confluence
import NativeCombinators as Atoms
import BoundedReduction as Raw
private module T = Ann.Syntax Ann.CatalogueAtom
private variable n : Nat

applied : (a b : Nat) (D E : T.Code n)
  → Native.Beta (Expand.expand (Prefix.annotated (Prefix.original (Basis.P a b))
        (Prefix.snoc (Prefix.snoc Prefix.empty D) E)))
      (Raw.pi (Expand.expand D) (Expand.opened E))
applied a b D E = Native.beta-trans
  (Inversion.beta-path (cong Image.expand
    (Erasure.annotated-erase (Prefix.original (Basis.P a b))
      (Prefix.snoc (Prefix.snoc Prefix.empty D) E) (zero , refl))))
  (Confluence.steps-beta (Atoms.P-beta a b (Expand.expand D) (Expand.expand E)))

opened : {f A : Native.Term n} {body : Native.Term (suc n)}
  → Native.Beta f (Raw.lam A body)
  → Native.Beta (Raw.app (Raw.shift f) (Raw.var fzero)) body
opened {body = body} p = Native.beta-trans
  (Algebra.beta-app (Algebra.beta-rename fsuc p) Native.beta-refl)
  (Native.beta-trans (Native.beta-step Raw.beta)
    (Inversion.beta-path (Readback.opening-identity body)))

product : (Γ : Bracket.Context n) (a b : Nat) (D : T.Code n) (E : T.Code (suc n))
  → Native.Beta (Expand.expand (Programs.product Γ a b D E))
      (Raw.pi (Expand.expand D) (Expand.expand E))
product Γ a b D E = Native.beta-trans
  (applied a b D (Bracket.compile-fixed Γ a D E))
  (Algebra.beta-pi Native.beta-refl
    (opened (Confluence.steps-beta
      (Image.image-sound (BracketProof.compiles-to-image Ann.classifier-program Γ a D E)))))
