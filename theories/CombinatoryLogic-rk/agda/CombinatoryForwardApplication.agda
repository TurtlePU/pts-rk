{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryForwardApplication where

-- Represent an ordinary intrinsic application by constructing its domain and
-- family metadata from actual represented encodings, not from native typing.
open import PTSPrelude
import Cubical.HITs.PropositionalTruncation as Trunc
open Trunc using (∣_∣₁; squash₁)
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryTypeCodes as Types
import CombinatoryRepresentationExistence as Exists
import CombinatoryBracketCorrectness as Bracket
import CombinatoryAbstraction as Abstract
import CombinatoryLogical as Logical
import CombinatoryTransport as Transport
private module S = A.CatalogueSource

import CombinatoryForwardFrames as Forward
import CombinatoryRepresentationFrames as Frames
import CombinatoryRepresentationGraph as Graph
import CombinatoryFrameProduct as Product
import Cubical.Foundations.Prelude as Path
open Path using (J; substRefl; symP; subst-filler)
import BoundedReduction as Raw
open Forward using (Witness; witness; Forward; retarget)

module Over {n : Nat} (Ω : S.Context n) (a b : Nat)
  (D : S.Code n) (D′ : C.Tm (S.world Ω)) (rd : S.Realizes Ω D D′)
  (pd : C.tyOf D′ ≡ (zero , C.U a)) where
  domain = C.El a D′ pd
  extended = S.extend Ω a D D′ rd pd
  private module Compile = Bracket.InContext Ω a D D′ rd pd

  application : {B : C.Ty (C.ext (S.world Ω) domain) b}
    (f x : C.Tm (S.world Ω))
    (pf : C.tyOf f ≡ (max (suc a) b , C.Pi domain B))
    (px : C.tyOf x ≡ (a , domain))
    → ∀ {raw-f raw-x} → Exists.Encoded extended B → Forward Ω f raw-f → Forward Ω x raw-x
    → Forward Ω (C.app domain B f x pf px) (Raw.app raw-f raw-x)
  application {B} f x pf px {raw-f} {raw-x} (Types.encoded body′ pb eb , coded) =
    Trunc.rec3 squash₁ make coded
    where
    make : Σ (S.Code (suc n)) (λ body → S.Realizes extended body body′)
      → Witness Ω f raw-f → Witness Ω x raw-x
      → Forward Ω (C.app domain B f x pf px) (Raw.app raw-f raw-x)
    make (body , rb) (witness fc rf ff) (witness xc rx fx) =
      ∣ witness (S.application a b D (Compile.program body) fc xc) (
        subst (S.Realizes Ω (S.application a b D (Compile.program body) fc xc))
          result-path (S.application-code a b rd re rf rx pd pe pf′ px)) (Raw.steps-app ff fx) ∣₁
      where
      result = Compile.compile rb
      E = Compile.Result.value result
      re = Compile.Result.realizes result
      pe : C.tyOf E ≡ (suc a , C.Pi domain (C.U b))
      pe = Compile.Result.sorted result ∙ cong (Bracket.abstract-type domain) pb
      module Family = Abstract.Family a b D′ pd body′ pb E pe (Compile.Result.law result)
      codomain : Logical.productFamily a b (D′ , pd) (E , pe) ≡ B
      codomain = Family.decoded ∙ eb
      pf′ : C.tyOf f ≡ (max (suc a) b , C.Pi domain (Logical.productFamily a b (D′ , pd) (E , pe)))
      pf′ = pf ∙ λ i → max (suc a) b , C.Pi domain (sym codomain i)
      result-path : C.runAp (C.makeAp {f = f} {x = x} domain
          (Logical.productFamily a b (D′ , pd) (E , pe)) pf′ px)
        ≡ C.app domain B f x pf px
      result-path = Transport.runAp-cong
        (C.makeAp {f = f} {x = x} domain (Logical.productFamily a b (D′ , pd) (E , pe)) pf′ px)
        (C.makeAp {f = f} {x = x} domain B pf px) refl refl
        (Transport.annotation-path refl codomain)

application : ∀ {n a b} (Ω : S.Context n) (A : C.Ty (S.world Ω) a)
  (B : C.Ty (C.ext (S.world Ω) A) b) (f x : C.Tm (S.world Ω))
  (pf : C.tyOf f ≡ (max (suc a) b , C.Pi A B)) (px : C.tyOf x ≡ (a , A))
  {raw-f raw-x} → Forward Ω f raw-f → Forward Ω x raw-x
  → Forward Ω (C.app A B f x pf px) (Raw.app raw-f raw-x)
application {n} {a} {b} Ω A B f x pf px {raw-f} {raw-x} = build encoding
  where
  encoding : Exists.Encoded Ω A
  encoding = Exists.convert (substRefl {B = λ Γ → C.Ty Γ a} A)
    (Graph.types A (Frames.frame n Ω refl))
  build : Exists.Encoded Ω A → Forward Ω f raw-f → Forward Ω x raw-x
    → Forward Ω (C.app A B f x pf px) (Raw.app raw-f raw-x)
  build (Types.encoded D′ pd ed , coded) cf cx = Trunc.rec squash₁ make coded
    where
    Γ = S.world Ω
    D = C.El a D′ pd
    p : (Γ , D) ≡ (Γ , A)
    p i = Γ , ed i
    extension-path : C.ext Γ D ≡ C.ext Γ A
    extension-path = cong Product.extension p
    B′ : C.Ty (C.ext Γ D) b
    B′ = Frames.pull-type extension-path B
    body-path : PathP (λ i → C.Ty (C.ext Γ (ed i)) b) B′ B
    body-path = symP (subst-filler (λ Δ → C.Ty Δ b) (sym extension-path) B)
    product-path : C.Pi D B′ ≡ C.Pi A B
    product-path = Product.product-transport p B
      ∙ substRefl {B = λ Δ → C.Ty Δ (max (suc a) b)} (C.Pi A B)
    pf′ : C.tyOf f ≡ (max (suc a) b , C.Pi D B′)
    pf′ = pf ∙ λ i → max (suc a) b , sym product-path i
    px′ : C.tyOf x ≡ (a , D)
    px′ = px ∙ λ i → a , sym ed i
    result-path : C.app D B′ f x pf′ px′ ≡ C.app A B f x pf px
    result-path = Transport.runAp-cong
      (C.makeAp {f = f} {x = x} D B′ pf′ px′)
      (C.makeAp {f = f} {x = x} A B pf px) refl refl
      (Transport.annotation-path ed body-path)
    make : Σ (S.Code n) (λ code → S.Realizes Ω code D′)
      → Forward Ω (C.app A B f x pf px) (Raw.app raw-f raw-x)
    make (code , rd) = retarget result-path
      (Over.application Ω a b code D′ rd pd f x pf′ px′ (Graph.types B G) cf cx)
      where
      G : Frames.Frame (C.ext Γ A)
      G = Frames.frame (suc n) (S.extend Ω a code D′ rd pd) extension-path

at-frame : ∀ {n} (Ω : S.Context n) {Y : Forward.World n} (p : Forward.actual Ω ≡ Y)
  (f x : C.Tm (fst Y)) (d : C.Ap f x) {raw-f raw-x}
  → Forward Ω (Forward.pull p f) raw-f → Forward Ω (Forward.pull p x) raw-x
  → Forward Ω (Forward.pull p (C.runAp d)) (Raw.app raw-f raw-x)
at-frame {n} Ω p = J (λ Y p → ∀ (f x : C.Tm (fst Y)) (d : C.Ap f x) {raw-f raw-x}
  → Forward Ω (Forward.pull p f) raw-f → Forward Ω (Forward.pull p x) raw-x
  → Forward Ω (Forward.pull p (C.runAp d)) (Raw.app raw-f raw-x)) base p
  where
  base : ∀ (f x : C.Tm (S.world Ω)) (d : C.Ap f x) {raw-f raw-x}
    → Forward Ω (Forward.pull {X = Forward.actual Ω} refl f) raw-f → Forward Ω (Forward.pull {X = Forward.actual Ω} refl x) raw-x
    → Forward Ω (Forward.pull {X = Forward.actual Ω} refl (C.runAp d)) (Raw.app raw-f raw-x)
  base f x d ff fx = retarget (sym (substRefl {B = C.Tm} (C.runAp d)))
    (retarget eq (application Ω D E f x pf px
      (retarget (substRefl {B = C.Tm} f) ff) (retarget (substRefl {B = C.Tm} x) fx)))
    where
    D = C.Ap.domain d
    E = C.Ap.codomain d
    pf = C.Ap.functionType d
    px = C.Ap.argumentType d ∙ λ i → C.Ap.domainRank d , C.ty-id D i
    eq : C.app D E f x pf px ≡ C.runAp d
    eq = Transport.runAp-cong (C.makeAp D E pf px) d refl refl refl
