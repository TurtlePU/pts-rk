{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRepresentationGraph where

open import PTSPrelude
open import Cubical.Foundations.HLevels using (isSet→SquareP)
open import Cubical.Foundations.Prelude using (isProp→isSet; isProp→PathP)
open import Cubical.Data.Unit.Base using (tt)
import Cubical.HITs.PropositionalTruncation as Trunc
open Trunc using (∥_∥₁; ∣_∣₁; squash₁)
import StrongCombinatory as C
import CombinatoryAnnotatedCode as Code
import CombinatoryRepresentationFrames as Frames
import CombinatoryRepresentationExistence as Exists
import CombinatoryFrameProduct as Product
import CombinatoryFrameApplicationGuard as Application
import CombinatoryFrameLeaves as Leaves
import CombinatoryFrameAtoms as Atoms
import CombinatoryFrameSubstitution as Substitution
import CombinatoryFrameLift as Lift

type-path : ∀ {Γ r} {A B : C.Ty Γ r} (p : A ≡ B) (F : Frames.Frame Γ)
  → (x : Frames.TyGraph A F) (y : Frames.TyGraph B F)
  → PathP (λ i → Frames.TyGraph (p i) F) x y
type-path p F u v = isProp→PathP (λ _ → Exists.encoded-prop) u v

term-path : ∀ {Γ} {t u : C.Tm Γ} (p : t ≡ u) (F : Frames.Frame Γ)
  → (x : Frames.TmGraph t F) (y : Frames.TmGraph u F)
  → PathP (λ i → Frames.TmGraph (p i) F) x y
term-path p F x y = isProp→PathP (λ _ → squash₁) x y

sub-path : ∀ {Γ Δ} {σ τ : C.Sub Γ Δ} (p : σ ≡ τ) (F : Frames.Frame Γ)
  → (x : Substitution.Graph σ F) (y : Substitution.Graph τ F)
  → PathP (λ i → Substitution.Graph (p i) F) x y
sub-path p F x y = isProp→PathP (λ _ → squash₁) x y

mutual
  contexts : (Γ : C.Con) → ∥ Frames.Frame Γ ∥₁
  types : ∀ {Γ r} (A : C.Ty Γ r) (F : Frames.Frame Γ) → Frames.TyGraph A F
  terms : ∀ {Γ} (t : C.Tm Γ) (F : Frames.Frame Γ) → Frames.TmGraph t F
  substitutions : ∀ {Γ Δ} (σ : C.Sub Γ Δ) (F : Frames.Frame Γ) → Substitution.Graph σ F

  applications : ∀ {Γ} {f x : C.Tm Γ} (d : C.Ap f x) (F : Frames.Frame Γ)
    → Frames.TmGraph f F → Frames.TmGraph x F → Frames.TmGraph (C.runAp d) F
  spines : ∀ {Γ k} {h : C.Tm Γ} (sp : C.Spine h k) (F : Frames.Frame Γ)
    → Frames.TmGraph h F → Frames.TmGraph (C.run sp) F

  applications {f = f} {x = x} d F df dx =
    Application.application (C.Ap.domain d) (C.Ap.codomain d) f x
      (C.Ap.functionType d) (C.Ap.argumentType d) F
      (types (C.Ap.domain d) F) (types (C.Ap.codomain d)) df dx
  spines {k = zero} sp F dh = dh
  spines {k = suc k} sp F dh =
    let previous = fst (C.spineData sp)
        x = fst (snd (C.spineData sp))
        d = snd (snd (C.spineData sp))
    in applications d F (spines {k = k} previous F dh) (terms x F)

  contexts C.empty' = ∣ Frames.empty ∣₁
  contexts (C.ext' Γ A) = Trunc.rec squash₁ (λ F → Frames.extend F A (types A F)) (contexts Γ)
  contexts (C.setCon Γ Δ p q i j) = isSet→SquareP {A = λ i j → ∥ Frames.Frame (C.setCon Γ Δ p q i j) ∥₁}
    (λ _ _ → isProp→isSet squash₁)
    (λ j → contexts (p j)) (λ j → contexts (q j)) (λ _ → contexts Γ) (λ _ → contexts Δ) i j

  types (C.subTy' A σ) F = Substitution.type A σ F (types A) (substitutions σ F)
  types (C.U' r) F = Leaves.universe-type r F
  types (C.El' r t pt) F = Leaves.decode t pt F (terms t F)
  types (C.Pi' A B) F = Product.product A B F (types A F) (types B)
  types (C.ty-id' A i) F = type-path (C.ty-id A) F
    (Substitution.type A C.id F (types A) (Substitution.identity F)) (types A F) i
  types (C.ty-comp' A σ τ i) F = type-path (C.ty-comp A σ τ) F
    (Substitution.type (C.subTy A σ) τ F
      (λ G → Substitution.type A σ G (types A) (substitutions σ G)) (substitutions τ F))
    (Substitution.type A (C.comp σ τ) F (types A)
      (Substitution.compose σ τ F (substitutions σ) (substitutions τ F))) i
  types (C.U-sub r σ i) F = type-path (C.U-sub r σ) F
    (Substitution.type (C.U r) σ F (Leaves.universe-type r) (substitutions σ F))
    (Leaves.universe-type r F) i
  types (C.El-sub r t p σ q i) F = type-path (C.El-sub r t p σ q) F
    (Substitution.type (C.El r t p) σ F (λ G → Leaves.decode t p G (terms t G)) (substitutions σ F))
    (Leaves.decode (C.subTm t σ) q F (Substitution.term t σ F (terms t) (substitutions σ F))) i
  types (C.El-univ r i) F = type-path (C.El-univ r) F
    (Leaves.decode (C.univ r) (C.univType r) F (Leaves.universe-term r F))
    (Leaves.universe-type r F) i
  types (C.Pi-sub A B σ i) F = type-path (C.Pi-sub A B σ) F
    (Substitution.type (C.Pi A B) σ F (λ G → Product.product A B G (types A G) (types B)) (substitutions σ F))
    (Product.product (C.subTy A σ) (C.subTy B (C.lift σ A)) F
      (Substitution.type A σ F (types A) (substitutions σ F))
      (λ G → Substitution.type B (C.lift σ A) G (types B) (Lift.lift σ A G (types A) (substitutions σ)))) i
  types (C.beta-P a b A B dA dB pA dBx pBx pP i) F =
    let head = Substitution.term (C.P a b) C.eps F (Atoms.atom (Code.base (Code.P a b)) tt) (Substitution.empty F)
        left = Leaves.decode (C.runAp dB) pP F
          (applications dB F (applications dA F head (terms A F)) (terms B F))
        right = Product.product (C.El a A pA) (C.ElApp dBx b pBx) F
          (Leaves.decode A pA F (terms A F))
          (λ G → Leaves.decode (C.runAp dBx) pBx G
            (applications dBx G
              (Substitution.term B (C.wk (C.El a A pA)) G (terms B)
                (Substitution.Extension.first (C.El a A pA) C.id G (Substitution.identity G)))
              (Substitution.Extension.second (C.El a A pA) C.id G (Substitution.identity G))))
    in type-path (C.beta-P a b A B dA dB pA dBx pBx pP) F left right i
  types (C.beta-I6 a b A dA pA pI i) F =
    let head = Substitution.term (C.I6 a b) C.eps F (Atoms.atom (Code.I6 a b) tt) (Substitution.empty F)
        left = Leaves.decode (C.runAp dA) pI F (applications dA F head (terms A F))
        right = Product.product (C.El a A pA) (C.U b) F
          (Leaves.decode A pA F (terms A F)) (Leaves.universe-type b)
    in type-path (C.beta-I6 a b A dA pA pI) F left right i
  types (C.beta-P3 a b c A dA pA pP i) F =
    let head = Substitution.term (C.P3 a b c) C.eps F (Atoms.atom (Code.P3 a b c) tt) (Substitution.empty F)
        left = Leaves.decode (C.runAp dA) pP F (applications dA F head (terms A F))
        right = Product.product (C.Pi (C.El a A pA) (C.U b)) (C.U c) F
          (Product.product (C.El a A pA) (C.U b) F
            (Leaves.decode A pA F (terms A F)) (Leaves.universe-type b)) (Leaves.universe-type c)
    in type-path (C.beta-P3 a b c A dA pA pP) F left right i
  types (C.decode-exposure-full-traced h g e σ ds t p D c θ cθ χ i) F =
    type-path (C.decode-exposure-full-traced h g e σ ds t p D c θ cθ χ) F
      (Leaves.decode t p F (terms t F)) (types D F) i
  types (C.decode-exposure-sort-traced h g k e d σ ds t p D c θ cθ χ i) F =
    type-path (C.decode-exposure-sort-traced h g k e d σ ds t p D c θ cθ χ) F
      (Leaves.decode t p F (terms t F)) (types D F) i
  types (C.decode-exposure-domain-traced h g j e σ ds t p D c θ cθ χ i) F =
    type-path (C.decode-exposure-domain-traced h g j e σ ds t p D c θ cθ χ) F
      (Leaves.decode t p F (terms t F)) (types D F) i
  types (C.decode-classifier-guarded h g t p D c i) F =
    type-path (C.decode-classifier-guarded h g t p D c) F
      (Leaves.decode t p F (terms t F)) (types D F) i
  types (C.setTy A B p q i j) F = isSet→SquareP {A = λ i j → Frames.TyGraph (C.setTy A B p q i j) F}
    (λ _ _ → isProp→isSet Exists.encoded-prop)
    (λ j → types (p j) F) (λ j → types (q j) F) (λ _ → types A F) (λ _ → types B F) i j

  terms (C.subTm' t σ) F = Substitution.term t σ F (terms t) (substitutions σ F)
  terms (C.sndS' {A = A} σ) F = Substitution.Extension.second A σ F (substitutions σ F)
  terms (C.univ' r) F = Leaves.universe-term r F
  terms (C.app' A B f x pf px) F = Application.application A B f x pf px F
    (types A F) (types B) (terms f F) (terms x F)
  terms (C.exposure-typed s g D C.exposure-classifier) F = Atoms.atom (Code.stage s) g F
  terms (C.classifier-atom h g) F = Atoms.atom (Code.classifier h) g F
  terms (C.I1-atom a) F = Atoms.atom (Code.I1 a) tt F
  terms (C.I6-atom a b) F = Atoms.atom (Code.I6 a b) tt F
  terms (C.I7-atom a b) F = Atoms.atom (Code.I7 a b) tt F
  terms (C.P3-atom a b c) F = Atoms.atom (Code.P3 a b c) tt F
  terms (C.K-typed a b D C.k-classifier) F = Atoms.atom (Code.base (Code.K a b)) tt F
  terms (C.P-typed a b D C.p-classifier) F = Atoms.atom (Code.base (Code.P a b)) tt F
  terms (C.S-typed a b c g D C.s-classifier) F = Atoms.atom (Code.base (Code.S a b c)) g F
  terms (C.tm-id t i) F = term-path (C.tm-id t) F
    (Substitution.term t C.id F (terms t) (Substitution.identity F)) (terms t F) i
  terms (C.tm-comp t σ τ i) F = term-path (C.tm-comp t σ τ) F
    (Substitution.term (C.subTm t σ) τ F
      (λ G → Substitution.term t σ G (terms t) (substitutions σ G)) (substitutions τ F))
    (Substitution.term t (C.comp σ τ) F (terms t)
      (Substitution.compose σ τ F (substitutions σ) (substitutions τ F))) i
  terms (C.beta-snd {A = A} σ t p q i) F = term-path (C.beta-snd σ t p q) F
    (Substitution.Extension.second A (C.pair σ t p) F
      (Substitution.pair A σ t p F (types A) (substitutions σ F) (terms t F))) (terms t F) i
  terms (C.univ-sub r σ i) F = term-path (C.univ-sub r σ) F
    (Substitution.term (C.univ r) σ F (Leaves.universe-term r) (substitutions σ F))
    (Leaves.universe-term r F) i
  terms (C.image-xi-guarded {f = f} {g = g} p q e h i) F =
    term-path (C.image-xi-guarded p q e h) F (terms f F) (terms g F) i
  terms (C.head-rebuild-guarded h g t u hf ru p i) F =
    term-path (C.head-rebuild-guarded h g t u hf ru p) F (terms t F) (terms u F) i
  terms (C.represented-equality-guarded ν A B t u rt ru e h i) F =
    term-path (C.represented-equality-guarded ν A B t u rt ru e h) F (terms t F) (terms u F) i
  terms (C.code-reflect-guarded r t u pt pu e h i) F =
    term-path (C.code-reflect-guarded r t u pt pu e h) F (terms t F) (terms u F) i
  terms (C.beta-I1-guarded a sp x dx p u v c h i) F =
    term-path (C.beta-I1-guarded a sp x dx p u v c h) F (terms u F) (terms v F) i

  terms (C.app-sub {f = f} {x = x} d σ e p i) F = term-path (C.app-sub d σ e p) F
    (Substitution.term (C.runAp d) σ F (λ G → applications d G (terms f G) (terms x G)) (substitutions σ F))
    (applications e F (Substitution.term f σ F (terms f) (substitutions σ F))
      (Substitution.term x σ F (terms x) (substitutions σ F))) i
  terms (C.beta-K-guarded a b sp x y dx dy p u v c h i) F =
    term-path (C.beta-K-guarded a b sp x y dx dy p u v c h) F (terms u F) (terms v F) i

  terms (C.beta-I7-guarded a b sp x dx p u v c h i) F =
    term-path (C.beta-I7-guarded a b sp x dx p u v c h) F (terms u F) (terms v F) i

  terms (C.beta-S-guarded a b c g sp f h x df dh dx fx hx fxhx p u v target e i) F =
    term-path (C.beta-S-guarded a b c g sp f h x df dh dx fx hx fxhx p u v target e) F (terms u F) (terms v F) i

  terms (C.setTm-guarded t u p q h i j) F = isSet→SquareP
    {A = λ i j → Frames.TmGraph (C.setTm-guarded t u p q h i j) F}
    (λ _ _ → isProp→isSet squash₁)
    (λ j → terms (p j) F) (λ j → terms (q j) F) (λ _ → terms t F) (λ _ → terms u F) i j

  substitutions C.id' F = Substitution.identity F
  substitutions C.eps' F = Substitution.empty F
  substitutions (C.comp' σ τ) F = Substitution.compose σ τ F (substitutions σ) (substitutions τ F)
  substitutions (C.pair' {A = A} σ t pt) F = Substitution.pair A σ t pt F
    (types A) (substitutions σ F) (terms t F)
  substitutions (C.fstS' {A = A} σ) F = Substitution.Extension.first A σ F (substitutions σ F)
  substitutions (C.id-left σ i) F = sub-path (C.id-left σ) F
    (Substitution.compose C.id σ F Substitution.identity (substitutions σ F)) (substitutions σ F) i
  substitutions (C.id-right σ i) F = sub-path (C.id-right σ) F
    (Substitution.compose σ C.id F (substitutions σ) (Substitution.identity F)) (substitutions σ F) i
  substitutions (C.assoc σ τ ν i) F = sub-path (C.assoc σ τ ν) F
    (Substitution.compose (C.comp σ τ) ν F
      (λ G → Substitution.compose σ τ G (substitutions σ) (substitutions τ G)) (substitutions ν F))
    (Substitution.compose σ (C.comp τ ν) F (substitutions σ)
      (Substitution.compose τ ν F (substitutions τ) (substitutions ν F))) i
  substitutions (C.eta-empty σ i) F = sub-path (C.eta-empty σ) F
    (substitutions σ F) (Substitution.empty F) i
  substitutions (C.beta-fst' {A = A} σ t p i) F = sub-path (C.beta-fst σ t p) F
    (Substitution.Extension.first A (C.pair σ t p) F
      (Substitution.pair A σ t p F (types A) (substitutions σ F) (terms t F))) (substitutions σ F) i
  substitutions (C.eta-pair {A = A} σ i) F = sub-path (C.eta-pair σ) F
    (Substitution.pair A (C.fstS σ) (C.sndS σ) (C.sndType σ) F (types A)
      (Substitution.Extension.first A σ F (substitutions σ F))
      (Substitution.Extension.second A σ F (substitutions σ F))) (substitutions σ F) i
  substitutions (C.pair-comp {A = A} σ t p τ q i) F = sub-path (C.pair-comp σ t p τ q) F
    (Substitution.compose (C.pair σ t p) τ F
      (λ G → Substitution.pair A σ t p G (types A) (substitutions σ G) (terms t G)) (substitutions τ F))
    (Substitution.pair A (C.comp σ τ) (C.subTm t τ) q F (types A)
      (Substitution.compose σ τ F (substitutions σ) (substitutions τ F))
      (Substitution.term t τ F (terms t) (substitutions τ F))) i
  substitutions (C.setSub σ τ p q i j) F = isSet→SquareP
    {A = λ i j → Substitution.Graph (C.setSub σ τ p q i j) F}
    (λ _ _ → isProp→isSet squash₁)
    (λ j → substitutions (p j) F) (λ j → substitutions (q j) F)
    (λ _ → substitutions σ F) (λ _ → substitutions τ F) i j
