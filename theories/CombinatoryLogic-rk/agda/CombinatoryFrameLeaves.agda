{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryFrameLeaves where

-- Actual source leaves are represented in every presentation of their context.
-- Context no-confusion and dependent extension injectivity come from the source.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (J; substRefl; fromPathP; symP)
open import Cubical.Data.Maybe.Properties using (¬nothing≡just; ¬just≡nothing)
open import Cubical.Data.Empty using (rec)
open import FiniteSyntax using (fzero)
import Cubical.HITs.PropositionalTruncation as Trunc
open Trunc using (∣_∣₁)
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryRepresentationExistence as Exists
import CombinatoryRepresentationFrames as Frames
import CombinatoryContextShape as Shape
private module S = A.CatalogueSource

pull-along : ∀ {Γ Δ} (p : Γ ≡ Δ) {v : C.Tm Γ} {t : C.Tm Δ}
  → PathP (λ i → C.Tm (p i)) v t → Frames.pull-term p t ≡ v
pull-along p q = fromPathP (symP q)

closed : (t : C.Tm C.empty) → Exists.Coded S.empty t
  → (F : Frames.Frame C.empty) → Frames.TmGraph t F
closed t coded (Frames.frame _ S.empty p) = subst (Exists.Coded S.empty)
  (sym (cong (λ p → Frames.pull-term p t) (C.setCon C.empty C.empty p refl)
    ∙ substRefl {B = C.Tm} t)) coded
closed t coded (Frames.frame _ (S.extend Ω r D D′ rd pd) p) =
  rec (¬just≡nothing (cong Shape.shape p))

here : ∀ {Γ a} (D : C.Ty Γ a) (F : Frames.Frame (C.ext Γ D))
  → Frames.TmGraph (C.q D) F
here D (Frames.frame _ S.empty p) = rec (¬nothing≡just (cong Shape.shape p))
here {Γ} {a} D (Frames.frame _ (S.extend Ω r E E′ re pe) p) =
  subst (Exists.Coded (S.extend Ω r E E′ re pe)) (sym equal)
    ∣ S.var fzero , S.variable-code fzero ∣₁
  where
  X : Shape.Extension
  X = S.world Ω , r , C.El r E′ pe
  Y : Shape.Extension
  Y = Γ , a , D
  e : X ≡ Y
  e = Shape.extension-injective p
  extension : Shape.Extension → C.Con
  extension (Γ , r , A) = C.ext Γ A
  q-path : PathP (λ i → C.Tm (extension (e i))) (C.q (C.El r E′ pe)) (C.q D)
  q-path i = C.q (snd (snd (e i)))
  equal : Frames.pull-term p (C.q D) ≡ C.q (C.El r E′ pe)
  equal = cong (λ p → Frames.pull-term p (C.q D))
      (C.setCon (extension X) (extension Y) p (cong extension e))
    ∙ pull-along (cong extension e) q-path


universe-term : ∀ {Γ} (r : Nat) (F : Frames.Frame Γ) → Frames.TmGraph (C.univ r) F
universe-term r (Frames.frame n Ω p) = subst (Exists.Coded Ω)
  (sym (pull-along p (λ i → C.univ {Γ = p i} r))) ∣ S.universe r , S.universe-code r ∣₁

universe-type : ∀ {Γ} (r : Nat) (F : Frames.Frame Γ) → Frames.TyGraph (C.U r) F
universe-type r (Frames.frame n Ω p) = Exists.convert
  (sym (fromPathP (symP (λ i → C.U {Γ = p i} r)))) (Exists.universe Ω r)

decode : ∀ {Γ r} (t : C.Tm Γ) (pt : C.tyOf t ≡ (zero , C.U r))
  (F : Frames.Frame Γ) → Frames.TmGraph t F → Frames.TyGraph (C.El r t pt) F
decode {r = r} t pt (Frames.frame n Ω p) = J
  (λ Γ p → (t : C.Tm Γ) (pt : C.tyOf t ≡ (zero , C.U r))
    → Frames.TmGraph t (Frames.frame n Ω p)
    → Frames.TyGraph (C.El r t pt) (Frames.frame n Ω p))
  (λ t pt coded → Exists.convert
    (sym (substRefl {B = λ Γ → C.Ty Γ r} (C.El r t pt)))
    (Exists.decode t pt (subst (Exists.Coded Ω) (substRefl {B = C.Tm} t) coded))) p t pt
