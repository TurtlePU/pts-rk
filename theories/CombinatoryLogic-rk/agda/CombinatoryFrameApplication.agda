{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryFrameApplication where

-- Application in one actual source world; domain/family metadata are derived
-- from the two type-encoding induction results, including a decoded domain
-- which is only propositionally equal to the application's displayed domain.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (J; substRefl; subst-filler; symP)
import Cubical.HITs.PropositionalTruncation as Trunc
open Trunc using (squash₁)
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryTypeCodes as Types
import CombinatoryRepresentationExistence as Exists
import CombinatoryEncodedApplication as Application
import CombinatoryRepresentationFrames as Frames
import CombinatoryFrameProduct as Product
import CombinatoryTransport as Transport
private module S = A.CatalogueSource

application : ∀ {n a b} (Ω : S.Context n) (A : C.Ty (S.world Ω) a)
  (B : C.Ty (C.ext (S.world Ω) A) b) (f x : C.Tm (S.world Ω))
  (pf : C.tyOf f ≡ (max (suc a) b , C.Pi A B)) (px : C.tyOf x ≡ (a , A))
  → Exists.Encoded Ω A
  → ((G : Frames.Frame (C.ext (S.world Ω) A)) → Frames.TyGraph B G)
  → Exists.Coded Ω f → Exists.Coded Ω x → Exists.Coded Ω (C.app A B f x pf px)
application {n} {a} {b} Ω A B f x pf px (Types.encoded D′ pd ed , coded) codomain cf cx =
  Trunc.rec squash₁ make coded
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
    → Exists.Coded Ω (C.app A B f x pf px)
  make (code , rd) = subst (Exists.Coded Ω) result-path
    (Application.Over.application Ω a b code D′ rd pd f x pf′ px′ (codomain G) cf cx)
    where
    G : Frames.Frame (C.ext Γ A)
    G = Frames.frame (suc n) (S.extend Ω a code D′ rd pd) extension-path


at-frame : ∀ {Γ a b} (A : C.Ty Γ a) (B : C.Ty (C.ext Γ A) b)
  (f x : C.Tm Γ) (pf : C.tyOf f ≡ (max (suc a) b , C.Pi A B))
  (px : C.tyOf x ≡ (a , A)) (F : Frames.Frame Γ)
  → Frames.TyGraph A F → ((G : Frames.Frame (C.ext Γ A)) → Frames.TyGraph B G)
  → Frames.TmGraph f F → Frames.TmGraph x F → Frames.TmGraph (C.app A B f x pf px) F
at-frame {a = a} {b = b} A B f x pf px (Frames.frame n Ω p) =
  J (λ Γ p → (A : C.Ty Γ a) (B : C.Ty (C.ext Γ A) b) (f x : C.Tm Γ)
    (pf : C.tyOf f ≡ (max (suc a) b , C.Pi A B)) (px : C.tyOf x ≡ (a , A))
    → Frames.TyGraph A (Frames.frame n Ω p)
    → ((G : Frames.Frame (C.ext Γ A)) → Frames.TyGraph B G)
    → Frames.TmGraph f (Frames.frame n Ω p) → Frames.TmGraph x (Frames.frame n Ω p)
    → Frames.TmGraph (C.app A B f x pf px) (Frames.frame n Ω p))
    base p A B f x pf px
  where
  base : (A : C.Ty (S.world Ω) a) (B : C.Ty (C.ext (S.world Ω) A) b)
    (f x : C.Tm (S.world Ω)) (pf : C.tyOf f ≡ (max (suc a) b , C.Pi A B))
    (px : C.tyOf x ≡ (a , A))
    → Frames.TyGraph A (Frames.frame n Ω refl)
    → ((G : Frames.Frame (C.ext (S.world Ω) A)) → Frames.TyGraph B G)
    → Frames.TmGraph f (Frames.frame n Ω refl) → Frames.TmGraph x (Frames.frame n Ω refl)
    → Frames.TmGraph (C.app A B f x pf px) (Frames.frame n Ω refl)
  base A B f x pf px ea eb ef ex = subst (Exists.Coded Ω)
    (sym (substRefl {B = C.Tm} (C.app A B f x pf px)))
    (application Ω A B f x pf px
      (Exists.convert (substRefl {B = λ Γ → C.Ty Γ a} A) ea) eb
      (subst (Exists.Coded Ω) (substRefl {B = C.Tm} f) ef)
      (subst (Exists.Coded Ω) (substRefl {B = C.Tm} x) ex))
