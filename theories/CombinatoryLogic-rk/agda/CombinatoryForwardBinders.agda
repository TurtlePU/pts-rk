{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryForwardBinders where

-- Exact forward lambda/product closure. The body continuation will be called
-- only on the original Graph child, in the constructed represented context.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (J; substRefl)
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
open import FiniteSyntax using (fsuc; fzero)
import Cubical.HITs.PropositionalTruncation as PT
open PT using (∣_∣₁; squash₁)
import StrongCombinatory as C
import AnnotatedCombinatorySource as Annotated
import CombinatoryAnnotatedCode as Code
import CombinatoryAnnotatedBracket as Compiler
import CombinatoryAnnotatedBracketProofs as CompilerProof
import CombinatoryCanonicalAtoms as Programs
import CombinatoryPrefixReannotation as Prefix
import CombinatoryPrefixReannotationErasure as Erasure
import CombinatoryRawBracket as Erase
import CatalogueBasis as Basis
import CombinatoryStrongRepresentation as Representation
import CombinatoryBracketCorrectness as Bracket
import CombinatoryProductCorrectness as Product
import CombinatoryQuotientTypeCodes as Codes
import CombinatoryQuotientAbstraction as Lambda
import CombinatoryRepresentationFrames as Frames
import CombinatoryForwardFrames as F
import CombinatoryNativeAnnotations as Ann
import DependentBracketImages as Images
import DependentCombinatoryReadback as Readback
import NativeCombinators as Atoms
import BoundedReduction as Raw
private module S = Annotated.CatalogueSource
open F using (Forward; Witness; witness; retarget)

compile-forward : ∀ {n} (Ω : S.Context n) a (D : S.Code n) (t : S.Code (suc n))
  → Raw.Steps (Ann.expand (Compiler.compile-fixed (S.declaration Ω) a D t))
      (Raw.lam (Ann.expand D) (Ann.expand t))
compile-forward Ω a D t = Images.image-sound
  (CompilerProof.compiles-to-image Code.classifier-program (S.declaration Ω) a D t)

opened : ∀ {n} {f A : Raw.Raw Nat n} {t : Raw.Raw Nat (suc n)}
  → Raw.Steps f (Raw.lam A t)
  → Raw.Steps (Raw.app (Raw.shift f) (Raw.var fzero)) t
opened {t = t} p = Raw.steps-trans
  (Raw.steps-app (Readback.rename-steps fsuc p) Raw.done)
  (subst (Raw.Steps _) (Readback.opening-identity t) (Raw.next Raw.beta Raw.done))

product-forward : ∀ {n} (Ω : S.Context n) a b (D : S.Code n) (E : S.Code (suc n))
  → Raw.Steps (Ann.expand (Programs.product (S.declaration Ω) a b D E))
      (Raw.pi (Ann.expand D) (Ann.expand E))
product-forward Ω a b D E = subst (λ f → Raw.Steps f (Raw.pi (Ann.expand D) (Ann.expand E)))
  (sym (cong Images.expand (Erasure.annotated-erase (Prefix.original (Basis.P a b))
    (Prefix.snoc (Prefix.snoc Prefix.empty D) (Compiler.compile-fixed (S.declaration Ω) a D E))
    (0 , refl))))
  (Raw.steps-trans (Atoms.P-beta a b (Ann.expand D)
    (Ann.expand (Compiler.compile-fixed (S.declaration Ω) a D E)))
    (Raw.steps-pi Raw.done (opened (compile-forward Ω a D E))))

module Binder {n a} (Ω : S.Context n) {Y : F.World n} (p : F.actual Ω ≡ Y)
  (D : C.Ty (fst Y) a) (code : S.Code n)
  (rd : S.Realizes Ω code (Codes.code (F.pull-type p D))) where
  D′ = F.pull-type p D
  value = Codes.code D′
  sorted = Codes.sorted D′
  domain = C.El a value sorted
  extended = S.extend Ω a code value rd sorted
  private module Compile = Bracket.InContext Ω a code value rd sorted
  private module Literal = Representation.InContext Ω a code value rd sorted

  domain-path : (F.actual Ω , domain) ≡ (Y , D)
  domain-path = F.domain-path p D (Codes.decoded D′)
  ext-path : F.actual extended ≡ F.extension (Y , D)
  ext-path = (λ i → S.world extended , Representation.environment-extension Ω a code value rd sorted i)
    ∙ cong F.extension domain-path

  private
    raw-ext-path : C.ext (S.world Ω) domain ≡ C.ext (fst Y) D
    raw-ext-path = cong (λ X → fst (F.extension X)) domain-path
    term-path : (t : C.Tm (C.ext (fst Y) D))
      → F.pull ext-path t ≡ Frames.pull-term raw-ext-path t
    term-path t = cong (λ e → Frames.pull-term e t)
      (C.setCon _ _ (cong fst ext-path) raw-ext-path)
    type-path : ∀ {b} (E : C.Ty (C.ext (fst Y) D) b)
      → F.pull-type ext-path E ≡ Frames.pull-type raw-ext-path E
    type-path {b} E = cong (λ e → Frames.pull-type {r = b} e E)
      (C.setCon _ _ (cong fst ext-path) raw-ext-path)

  abstraction : ∀ (t : C.Tm (C.ext (fst Y) D)) {A body}
    → Raw.Steps (Ann.expand code) A
    → Forward extended (F.pull ext-path t) body
    → Forward Ω (F.pull p (Lambda.abstraction D t)) (Raw.lam A body)
  abstraction t {A} {body} hA = PT.rec squash₁ make
    where
    body′ = Frames.pull-term raw-ext-path t
    make : Witness extended (F.pull ext-path t) body
      → Forward Ω (F.pull p (Lambda.abstraction D t)) (Raw.lam A body)
    make (witness body-code rb hb) = retarget result-path
      ∣ witness (Compile.program body-code) (Compile.Result.realizes result)
        (Raw.steps-trans (compile-forward Ω a code body-code) (Raw.steps-lam hA hb)) ∣₁
      where
      rb′ : S.Realizes extended body-code body′
      rb′ = subst (S.Realizes extended body-code) (term-path t) rb
      result = Compile.compile rb′
      literal = Literal.literal rb′
      agrees : Compile.Result.value result ≡ Lambda.abstraction domain body′
      agrees = PT.rec (C.setTm _ _) (λ im → C.image-xi literal im refl)
        (Lambda.literal domain body′)
      result-path : Compile.Result.value result ≡ F.pull p (Lambda.abstraction D t)
      result-path = agrees ∙ F.abstraction-pull domain-path t
        ∙ F.pull-congruence (cong fst domain-path) p (Lambda.abstraction D t)

  product : ∀ {b} (E : C.Ty (C.ext (fst Y) D) b) {A B}
    → Raw.Steps (Ann.expand code) A
    → Forward extended (F.pull ext-path (Codes.code E)) B
    → Forward Ω (F.pull p (Codes.code (C.Pi D E))) (Raw.pi A B)
  product {b} E {A} {B} hA = PT.rec squash₁ make
    where
    E′ = Frames.pull-type raw-ext-path E
    make : Witness extended (F.pull ext-path (Codes.code E)) B
      → Forward Ω (F.pull p (Codes.code (C.Pi D E))) (Raw.pi A B)
    make (witness body rb hb) = retarget result-path
      ∣ witness (Programs.product (S.declaration Ω) a b code body) Output.realizes
        (Raw.steps-trans (product-forward Ω a b code body) (Raw.steps-pi hA hb)) ∣₁
      where
      rb′ : S.Realizes extended body (Codes.code E′)
      rb′ = subst (S.Realizes extended body)
        (F.pull-code ext-path E ∙ cong Codes.code (type-path E)) rb
      module Output = Product.Product Ω a b code value rd sorted body
        (Codes.code E′) rb′ (Codes.sorted E′)
      decoded : C.El (max (suc a) b) Output.value Output.sorted ≡ C.Pi domain E′
      decoded = Output.decoded ∙ cong (C.Pi domain) (Codes.decoded E′)
      agrees : Output.value ≡ Codes.code (C.Pi domain E′)
      agrees = C.code-reflect (max (suc a) b) Output.value (Codes.code (C.Pi domain E′))
        Output.sorted (Codes.sorted (C.Pi domain E′))
        (decoded ∙ sym (Codes.decoded (C.Pi domain E′)))
      result-path : Output.value ≡ F.pull p (Codes.code (C.Pi D E))
      result-path = agrees ∙ cong Codes.code (F.product-pull domain-path E)
        ∙ sym (F.pull-code (cong fst domain-path) (C.Pi D E))
        ∙ F.pull-congruence (cong fst domain-path) p (Codes.code (C.Pi D E))
