{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryFrameProduct where

-- The Pi case for the context-relative source representability induction.
-- The two premises are exactly the domain and codomain induction results.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (J; substRefl; subst-filler)
import Cubical.HITs.PropositionalTruncation as Trunc
open Trunc using (∣_∣₁)
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryTypeCodes as Types
import CombinatoryRepresentationExistence as Exists
import CombinatoryEncodedProduct as Product
import CombinatoryRepresentationFrames as Frames
private module S = A.CatalogueSource
open Frames using (Frame; frame; length; context; world-path; pull-type; TyGraph)

Domain : Nat → Set
Domain a = Σ C.Con (λ Γ → C.Ty Γ a)

extension : ∀ {a} → Domain a → C.Con
extension (Γ , A) = C.ext Γ A

domain-path : ∀ {Γ Δ a} (p : Γ ≡ Δ) (A : C.Ty Δ a) {D : C.Ty Γ a}
  → D ≡ pull-type p A → (Γ , D) ≡ (Δ , A)
domain-path {Γ} {a = a} p A e = cong (λ D → Γ , D) e ∙ sym
  (λ i → sym p i , subst-filler (λ Γ → C.Ty Γ a) (sym p) A i)

product-transport : ∀ {a b} {X Y : Domain a} (p : X ≡ Y)
  (B : C.Ty (extension Y) b)
  → C.Pi (snd X) (pull-type (cong extension p) B)
    ≡ pull-type (cong fst p) (C.Pi (snd Y) B)
product-transport {a} {b} {X} p = J
  (λ Y p → (B : C.Ty (extension Y) b)
    → C.Pi (snd X) (pull-type (cong extension p) B)
      ≡ pull-type (cong fst p) (C.Pi (snd Y) B))
  (λ B → cong (C.Pi (snd X)) (substRefl {B = λ Γ → C.Ty Γ b} B)
    ∙ sym (substRefl {B = λ Γ → C.Ty Γ (max (suc a) b)} (C.Pi (snd X) B))) p

abstract
  product : ∀ {Γ a b} (A : C.Ty Γ a) (B : C.Ty (C.ext Γ A) b)
    (F : Frame Γ) → TyGraph A F → ((G : Frame (C.ext Γ A)) → TyGraph B G)
    → TyGraph (C.Pi A B) F
  product {Γ} {a} {b} A B F (Types.encoded t pt et , coded) codomain =
    Trunc.rec Exists.encoded-prop make coded
    where
    D : C.Ty (S.world (context F)) a
    D = C.El a t pt
    p : (S.world (context F) , D) ≡ (Γ , A)
    p = domain-path (world-path F) A et
    B′ : C.Ty (C.ext (S.world (context F)) D) b
    B′ = pull-type (cong extension p) B
    result-type : C.Pi D B′ ≡ pull-type (world-path F) (C.Pi A B)
    result-type = product-transport p B ∙ cong (λ e → pull-type e (C.Pi A B))
      (C.setCon (S.world (context F)) Γ (cong fst p) (world-path F))
    make : Σ (S.Code (length F)) (λ code → S.Realizes (context F) code t)
      → TyGraph (C.Pi A B) F
    make (code , rt) = Exists.convert result-type
      (Product.Over.product (context F) a b code t rt pt (codomain G))
      where
      G : Frame (C.ext Γ A)
      G = frame (suc (length F)) (S.extend (context F) a code t rt pt) (cong extension p)
