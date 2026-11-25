{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryQuotientAbstraction where

-- Quotient-valued abstraction is total. Raw representations are eliminated
-- only into a proposition; neither a raw context nor a body tree is chosen.
open import PTSPrelude
open import Cubical.Foundations.HLevels using (isPropΣ)
open import Cubical.Foundations.Prelude using (J; substRefl; isProp)
import Cubical.HITs.PropositionalTruncation as Trunc
open Trunc using (∥_∥₁; ∣_∣₁; squash₁)
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryTypeCodes as Types
import CombinatoryRepresentationExistence as Exists
import CombinatoryRepresentationFrames as Frames
import CombinatoryRepresentationGraph as Graph
import CombinatoryFrameProduct as Product
import CombinatoryAbstraction as Beta
import CombinatoryBracketCorrectness as Bracket
import CombinatoryStrongRepresentation as Representation
import CombinatoryTransport as Transport
private module S = A.CatalogueSource

law-prop : ∀ {Γ a} (D : C.Ty Γ a) (b : C.Tm (C.ext Γ D)) (f : C.Tm Γ)
  → isProp (Beta.Law D b f)
law-prop D b f p q i σ x px d e = C.setTm (C.runAp d)
  (C.subTm b (C.pair σ x px)) (p σ x px d e) (q σ x px d e) i

Value : ∀ {Γ a} (D : C.Ty Γ a) → C.Tm (C.ext Γ D) → Set
Value D b = Σ (Exists.AbstractValue D b) (λ f → Beta.Law D b (fst f))

value-prop : ∀ {Γ a} {D : C.Ty Γ a} {b : C.Tm (C.ext Γ D)} → isProp (Value D b)
value-prop {D = D} {b} = isPropΣ Exists.abstract-value-prop (λ f → law-prop D b (fst f))

module InContext {n : Nat} (Ω : S.Context n) (a : Nat)
  (D : S.Code n) (D′ : C.Tm (S.world Ω)) (rd : S.Realizes Ω D D′)
  (pd : C.tyOf D′ ≡ (zero , C.U a)) where
  private
    module Compile = Bracket.InContext Ω a D D′ rd pd
    module Literal = Representation.InContext Ω a D D′ rd pd

  construct : {b : C.Tm (C.ext (S.world Ω) Compile.domain)}
    → Exists.Coded Compile.extended b → Value Compile.domain b
  construct = Trunc.rec value-prop (λ (t , rt) →
    let result = Compile.compile rt
    in (Compile.Result.value result , ∣ Literal.literal rt ∣₁) , Compile.Result.law result)

move : ∀ {a} {X Y : Product.Domain a} (p : X ≡ Y)
  (b : C.Tm (Product.extension Y))
  → Value (snd X) (Frames.pull-term (cong Product.extension p) b) → Value (snd Y) b
move {a} {X} p = J
  (λ Y p → (b : C.Tm (Product.extension Y))
    → Value (snd X) (Frames.pull-term (cong Product.extension p) b) → Value (snd Y) b)
  (λ b v → subst (Value (snd X)) (substRefl {B = C.Tm} b) v) p

abstract
  in-frame : ∀ {Γ a} (D : C.Ty Γ a) (b : C.Tm (C.ext Γ D))
    (F : Frames.Frame Γ) → Frames.TyGraph D F
    → ((G : Frames.Frame (C.ext Γ D)) → Frames.TmGraph b G) → Value D b
  in-frame {Γ} {a} D b F (Types.encoded t pt et , coded) body =
    Trunc.rec value-prop make coded
    where
    domain : C.Ty (S.world (Frames.context F)) a
    domain = C.El a t pt
    p : (S.world (Frames.context F) , domain) ≡ (Γ , D)
    p = Product.domain-path (Frames.world-path F) D et
    make : Σ (S.Code (Frames.length F)) (λ code → S.Realizes (Frames.context F) code t)
      → Value D b
    make (code , rt) = move p b
      (InContext.construct (Frames.context F) a code t rt pt (body G))
      where
      G : Frames.Frame (C.ext Γ D)
      G = Frames.frame (suc (Frames.length F)) (S.extend (Frames.context F) a code t rt pt)
        (cong Product.extension p)

  construct : ∀ {Γ a} (D : C.Ty Γ a) (b : C.Tm (C.ext Γ D)) → Value D b
  construct {Γ} D b = Trunc.rec value-prop
    (λ F → in-frame D b F (Graph.types D F) (Graph.terms b)) (Graph.contexts Γ)

abstraction : ∀ {Γ a} (D : C.Ty Γ a) → C.Tm (C.ext Γ D) → C.Tm Γ
abstraction D b = fst (fst (construct D b))

literal : ∀ {Γ a} (D : C.Ty Γ a) (b : C.Tm (C.ext Γ D))
  → ∥ C.LiteralImage D (abstraction D b) b ∥₁
literal D b = snd (fst (construct D b))

sorted : ∀ {Γ a} (D : C.Ty Γ a) (b : C.Tm (C.ext Γ D))
  → C.tyOf (abstraction D b) ≡ C.abstractType D (C.tyOf b)
sorted D b = Trunc.rec (C.rankedSet (C.tyOf (abstraction D b)) (C.abstractType D (C.tyOf b)))
  C.imageType (literal D b)

beta : ∀ {Γ a} (D : C.Ty Γ a) (b : C.Tm (C.ext Γ D)) → Beta.Law D b (abstraction D b)
beta D b = snd (construct D b)

-- The ordinary typed lambda rule and its beta equation are derived from the
-- binder-free compiler. The annotation and original result-type guard remain.
classifier : ∀ {Γ a b} (D : C.Ty Γ a) (E : C.Ty (C.ext Γ D) b)
  (body : C.Tm (C.ext Γ D)) → C.tyOf body ≡ (b , E)
  → C.tyOf (abstraction D body) ≡ (max (suc a) b , C.Pi D E)
classifier D E body p = sorted D body ∙ cong (C.abstractType D) p

direct-beta : ∀ {Γ a b} (D : C.Ty Γ a) (E : C.Ty (C.ext Γ D) b)
  (body : C.Tm (C.ext Γ D)) (pBody : C.tyOf body ≡ (b , E))
  (x : C.Tm Γ) (px : C.tyOf x ≡ (a , C.subTy D C.id))
  → C.app-guarded D E (abstraction D body) x (classifier D E body pBody) px
    ≡ C.subTm body (C.single D x px)
direct-beta {Γ} {a} {b} D E body pBody x px =
  sym (Transport.runAp-cong shifted applied (C.tm-id (abstraction D body)) refl refl)
  ∙ beta D body C.id x px shifted
      (Transport.apTy-cong shifted applied (C.tm-id (abstraction D body)) refl refl
        ∙ sym (cong (λ T → C.subRanked T (C.single D x px)) pBody))
  where
  applied : C.Ap (abstraction D body) x
  applied = C.ap a b D E (classifier D E body pBody) px
  shifted : C.Ap (C.subTm (abstraction D body) C.id) x
  shifted = Transport.retargetAp applied (sym (C.tm-id (abstraction D body))) refl
