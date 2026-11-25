{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCanonicalAtoms where

-- Fixed canonical images assembled in annotated combinator syntax.
-- The parameterized templates keep the actual compiler's generated metadata
-- opaque during proof elaboration. Public atoms instantiate that compiler;
-- no proof, native term or lambda-node intermediate enters their computation.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueBasis as B
import CatalogueStages as St
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryPrefixReannotation as P
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

empty : C.Context zero
empty ()

extend : C.Context n → Nat → T.Code n → C.Context (suc n)
extend {n} Γ a D i = St.fin-cases (λ _ → Σ Nat (λ _ → T.Code (suc n))) i
  (a , T.rename fsuc D)
  (λ j → fst (Γ j) , T.rename fsuc (snd (Γ j)))

FunctionBuilder : Set
FunctionBuilder = ∀ {n} → C.Context n → Nat → T.Code n → T.Code (suc n) → T.Code n

ProductBuilder : Set
ProductBuilder = ∀ {n} → C.Context n → Nat → Nat → T.Code n → T.Code (suc n) → T.Code n

product : C.Context n → Nat → Nat → T.Code n → T.Code (suc n) → T.Code n
product Γ a b D E = P.annotated (P.original (B.P a b))
  (P.snoc (P.snoc P.empty D) (C.compile-fixed Γ a D E))

module WithBuilder (build : FunctionBuilder) (make-product : ProductBuilder) where
  module Identity (a : Nat) where
    Γ₁ = extend empty zero (T.universe a)
    body : T.Code 1
    body = build Γ₁ a (T.var fzero) (T.var fzero)
    code : T.Code zero
    code = build empty zero (T.universe a) body

  module Constant (a b : Nat) where
    Γ₁ = extend empty zero (T.universe a)
    Γ₂ = extend Γ₁ zero (T.universe b)
    Γ₃ = extend Γ₂ a (T.var (fsuc fzero))
    body₃ : T.Code 3
    body₃ = build Γ₃ b (T.var (fsuc fzero)) (T.var (fsuc fzero))
    body₂ : T.Code 2
    body₂ = build Γ₂ a (T.var (fsuc fzero)) body₃
    body₁ : T.Code 1
    body₁ = build Γ₁ zero (T.universe b) body₂
    code : T.Code zero
    code = build empty zero (T.universe a) body₁

  module SortProduct (a b : Nat) where
    Γ₁ = extend empty zero (T.universe a)
    body : T.Code 1
    body = make-product Γ₁ a zero (T.var fzero) (T.universe b)
    code : T.Code zero
    code = build empty zero (T.universe a) body

  module SortLambda (a b : Nat) where
    Γ₁ = extend empty zero (T.universe a)
    body : T.Code 1
    body = build Γ₁ a (T.var fzero) (T.universe b)
    code : T.Code zero
    code = build empty zero (T.universe a) body

  module ProductFamily (a b c : Nat) where
    Γ₁ = extend empty zero (T.universe a)
    F : T.Code 1
    F = make-product Γ₁ a zero (T.var fzero) (T.universe b)
    body : T.Code 1
    body = make-product Γ₁ (suc a) zero F (T.universe c)
    code : T.Code zero
    code = build empty zero (T.universe a) body

  module Product (a b : Nat) where
    Γ₁ = extend empty zero (T.universe a)
    F : T.Code 1
    F = make-product Γ₁ a zero (T.var fzero) (T.universe b)
    Γ₂ = extend Γ₁ (suc a) F
    D : T.Code 2
    D = T.var (fsuc fzero)
    Γ₃ = extend Γ₂ a D
    E : T.Code 3
    E = T.application a zero (T.var (fsuc (fsuc fzero)))
      (build Γ₃ a (T.var (fsuc (fsuc fzero))) (T.universe b))
      (T.var (fsuc fzero)) (T.var fzero)
    body₂ : T.Code 2
    body₂ = make-product Γ₂ a b D E
    body₁ : T.Code 1
    body₁ = build Γ₁ (suc a) F body₂
    code : T.Code zero
    code = build empty zero (T.universe a) body₁

  -- Universe-valued application: the classifier family is the explicitly
  -- constructed constant sort family. Every metadata child is source code.
  type-app : C.Context n → Nat → Nat → T.Code n → T.Code n → T.Code n → T.Code n
  type-app Γ a r D f x = T.application a zero D (build Γ a D (T.universe r)) f x

  module Distribution (a b c : Nat) where
    private
      v0 : ∀ {n} → T.Code (suc n)
      v0 = T.var fzero
      v1 : ∀ {n} → T.Code (suc (suc n))
      v1 = T.var (fsuc fzero)
      v2 : ∀ {n} → T.Code (suc (suc (suc n)))
      v2 = T.var (fsuc (fsuc fzero))
      v3 : ∀ {n} → T.Code (suc (suc (suc (suc n))))
      v3 = T.var (fsuc (fsuc (fsuc fzero)))
      v4 : ∀ {n} → T.Code (suc (suc (suc (suc (suc n)))))
      v4 = T.var (fsuc (fsuc (fsuc (fsuc fzero))))
      v5 : ∀ {n} → T.Code (suc (suc (suc (suc (suc (suc n))))))
      v5 = T.var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
      shift : ∀ {n} → T.Code n → T.Code (suc n)
      shift = T.rename fsuc

    Γ₁ = extend empty zero (T.universe a)
    Btype : T.Code 1
    Btype = make-product Γ₁ a zero v0 (T.universe b)
    Γ₂ = extend Γ₁ (suc a) Btype
    ΓBx = extend Γ₂ a v1
    BxC : T.Code 3
    BxC = type-app ΓBx a b v2 v1 v0
    Cbody : T.Code 3
    Cbody = make-product ΓBx b zero BxC (T.universe c)
    Cfamily : T.Code 2
    Cfamily = build Γ₂ a v1 Cbody
    Ctype : T.Code 2
    Ctype = make-product Γ₂ a (suc b) v1 Cbody
    Γ₃ = extend Γ₂ (max (suc a) (suc b)) Ctype
    ΓFx = extend Γ₃ a v2
    BxF : T.Code 4
    BxF = type-app ΓFx a b v3 v2 v0
    CxF : T.Code 4
    CxF = T.application a (suc b) v3 (shift (shift Cfamily)) v1 v0
    ΓFxy = extend ΓFx b BxF
    CxyF : T.Code 5
    CxyF = type-app ΓFxy b c (shift BxF) (shift CxF) v0
    Fbody : T.Code 4
    Fbody = make-product ΓFx b c BxF CxyF
    Ffamily : T.Code 3
    Ffamily = build Γ₃ a v2 Fbody
    Ftype : T.Code 3
    Ftype = make-product Γ₃ a (max (suc b) c) v2 Fbody
    Γ₄ = extend Γ₃ (max (suc a) (max (suc b) c)) Ftype
    ΓGx = extend Γ₄ a v3
    BxG : T.Code 5
    BxG = type-app ΓGx a b v4 v3 v0
    Gtype : T.Code 4
    Gtype = make-product Γ₄ a b v3 BxG
    Γ₅ = extend Γ₄ (max (suc a) b) Gtype
    Γ₆ = extend Γ₅ a v4
    Bx : T.Code 6
    Bx = type-app Γ₆ a b v5 v4 v0
    Cx : T.Code 6
    Cx = T.application a (suc b) v5 (shift (shift (shift (shift Cfamily)))) v3 v0
    fx : T.Code 6
    fx = T.application a (max (suc b) c) v5 (shift (shift (shift Ffamily))) v2 v0
    gx : T.Code 6
    gx = T.application a b v5 v4 v1 v0
    body : T.Code 6
    body = T.application b c Bx Cx fx gx
    body₅ : T.Code 5
    body₅ = build Γ₅ a v4 body
    body₄ : T.Code 4
    body₄ = build Γ₄ (max (suc a) b) Gtype body₅
    body₃ : T.Code 3
    body₃ = build Γ₃ (max (suc a) (max (suc b) c)) Ftype body₄
    body₂ : T.Code 2
    body₂ = build Γ₂ (max (suc a) (suc b)) Ctype body₃
    body₁ : T.Code 1
    body₁ = build Γ₁ (suc a) Btype body₂
    code : T.Code zero
    code = build empty zero (T.universe a) body₁

  basis : B.Atom → T.Code zero
  basis (B.K a b) = Constant.code a b
  basis (B.P a b) = Product.code a b
  basis (B.S a b c) = Distribution.code a b c
  basis (B.I1 a) = Identity.code a
  basis (B.I6 a b) = SortProduct.code a b
  basis (B.I7 a b) = SortLambda.code a b
  basis (B.P3 a b c) = ProductFamily.code a b c

I1 : Nat → T.Code zero
I1 a = WithBuilder.Identity.code C.compile-fixed product a

K : Nat → Nat → T.Code zero
K a b = WithBuilder.Constant.code C.compile-fixed product a b

I6 : Nat → Nat → T.Code zero
I6 = WithBuilder.SortProduct.code C.compile-fixed product

I7 : Nat → Nat → T.Code zero
I7 = WithBuilder.SortLambda.code C.compile-fixed product

P3 : Nat → Nat → Nat → T.Code zero
P3 = WithBuilder.ProductFamily.code C.compile-fixed product

P : Nat → Nat → T.Code zero
P = WithBuilder.Product.code C.compile-fixed product

S : Nat → Nat → Nat → T.Code zero
S = WithBuilder.Distribution.code C.compile-fixed product

basis : B.Atom → T.Code zero
basis = WithBuilder.basis C.compile-fixed product
