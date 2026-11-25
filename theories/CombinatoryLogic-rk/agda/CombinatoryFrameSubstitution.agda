{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryFrameSubstitution where

-- A substitution returns its actual represented target frame, so composition
-- threads the intermediate context instead of interpreting a synthesized one.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (fromPathP; symP; subst-filler; transport-filler)
import Cubical.HITs.PropositionalTruncation as Trunc
open Trunc using (∥_∥₁; ∣_∣₁; squash₁)
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryRepresentationExistence as Exists
import CombinatoryRepresentationFrames as Frames
import CombinatoryFrameLeaves as Leaves
import CombinatoryRepresentedSubstitution as Represented
import CombinatoryContextShape as Shape
import CombinatoryTypeCodes as Types
open import Cubical.Data.Maybe.Properties using (¬nothing≡just)
open import Cubical.Data.Empty using (rec)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Foundations.HLevels using (isProp×)
private module S = A.CatalogueSource
open Frames using (Frame; context; world-path; pull-type; pull-term; TyGraph; TmGraph)

record Result {Γ Δ : C.Con} (σ : C.Sub Γ Δ) (F : Frame Γ) : Set where
  constructor result
  field
    target : Frame Δ
    arrow : C.Sub (S.world (context F)) (S.world (context target))
    related : PathP (λ i → C.Sub (world-path F i) (world-path target i)) arrow σ
    represented : Represented.Represented (context F) (context target) arrow
open Result public

Graph : ∀ {Γ Δ} → C.Sub Γ Δ → Frame Γ → Set
Graph σ F = ∥ Result σ F ∥₁

identity : ∀ {Γ} (F : Frame Γ) → Graph C.id F
identity F = ∣ result F C.id (λ i → C.id {Γ = world-path F i})
  (Represented.identity (context F)) ∣₁

empty : ∀ {Γ} (F : Frame Γ) → Graph C.eps F
empty F = ∣ result Frames.empty C.eps (λ i → C.eps {Γ = world-path F i})
  (Represented.empty (context F)) ∣₁

compose : ∀ {Γ Δ Θ} (σ : C.Sub Δ Θ) (τ : C.Sub Γ Δ) (F : Frame Γ)
  → ((G : Frame Δ) → Graph σ G) → Graph τ F → Graph (C.comp σ τ) F
compose σ τ F σ-graph = Trunc.rec squash₁ (λ d → Trunc.map
  (λ e → result (target e) (C.comp (arrow e) (arrow d))
    (λ i → C.comp (related e i) (related d i))
    (Represented.compose (represented e) (represented d))) (σ-graph (target d)))

abstract
  term : ∀ {Γ Δ} (t : C.Tm Δ) (σ : C.Sub Γ Δ) (F : Frame Γ)
    → ((G : Frame Δ) → TmGraph t G) → Graph σ F → TmGraph (C.subTm t σ) F
  term t σ F t-graph = Trunc.rec squash₁ (λ d → subst (Exists.Coded (context F))
    (sym (Leaves.pull-along (world-path F)
      (λ i → C.subTm (symP (subst-filler C.Tm (sym (world-path (target d))) t) i)
        (related d i))))
    (Represented.term (represented d) (t-graph (target d))))

abstract
  type : ∀ {Γ Δ r} (A : C.Ty Δ r) (σ : C.Sub Γ Δ) (F : Frame Γ)
    → ((G : Frame Δ) → TyGraph A G) → Graph σ F → TyGraph (C.subTy A σ) F
  type {r = r} A σ F A-graph = Trunc.rec Exists.encoded-prop (λ d → Exists.convert
    (sym (fromPathP (symP (λ i → C.subTy
      (symP (subst-filler (λ Γ → C.Ty Γ r) (sym (world-path (target d))) A) i)
      (related d i)))))
    (Represented.type (represented d) (A-graph (target d))))


module Extension {Γ Δ : C.Con} {a : Nat} (A : C.Ty Δ a)
  (σ : C.Sub Γ (C.ext Δ A)) (F : Frame Γ) where
  private
    extension : Shape.Extension → C.Con
    extension (Γ , r , A) = C.ext Γ A

    inspect : Result σ F → Graph (C.fstS σ) F × TmGraph (C.sndS σ) F
    inspect (result (Frames.frame _ S.empty p) arrow relation represented) =
      rec (¬nothing≡just (cong Shape.shape p))
    inspect (result (Frames.frame _ (S.extend Ω r D D′ rd pd) p) arrow relation represented) =
      ∣ result (Frames.frame _ Ω (cong fst parameters)) (C.fstS arrow)
          (λ i → C.fstS (related′ i))
          (Represented.Extension.first (context F) Ω r D D′ rd pd arrow represented) ∣₁ ,
      subst (Exists.Coded (context F))
        (sym (Leaves.pull-along (world-path F) (λ i → C.sndS (related′ i))))
        (Represented.Extension.second (context F) Ω r D D′ rd pd arrow represented)
      where
      parameters : (S.world Ω , r , C.El r D′ pd) ≡ (Δ , a , A)
      parameters = Shape.extension-injective p
      extension-path : C.ext (S.world Ω) (C.El r D′ pd) ≡ C.ext Δ A
      extension-path = cong extension parameters
      related′ : PathP (λ i → C.Sub (world-path F i) (extension-path i)) arrow σ
      related′ = transport
        (λ j → PathP (λ i → C.Sub (world-path F i)
          (C.setCon (C.ext (S.world Ω) (C.El r D′ pd)) (C.ext Δ A) p extension-path j i)) arrow σ)
        relation

  projections : Graph σ F → Graph (C.fstS σ) F × TmGraph (C.sndS σ) F
  projections = Trunc.rec (isProp× squash₁ squash₁) inspect

  first : Graph σ F → Graph (C.fstS σ) F
  first d = fst (projections d)

  second : Graph σ F → TmGraph (C.sndS σ) F
  second d = snd (projections d)


pair : ∀ {Γ Δ a} (A : C.Ty Δ a) (σ : C.Sub Γ Δ) (t : C.Tm Γ)
  (pt : C.tyOf t ≡ (a , C.subTy A σ)) (F : Frame Γ)
  → ((G : Frame Δ) → TyGraph A G) → Graph σ F → TmGraph t F
  → Graph (C.pair σ t pt) F
pair {Γ} {Δ} {a} A σ t pt F A-graph σ-graph t-graph = Trunc.rec squash₁ build σ-graph
  where
  build : Result σ F → Graph (C.pair σ t pt) F
  build d with A-graph (target d)
  ... | Types.encoded D′ pd ed , coded = Trunc.map make coded
    where
    G = target d
    D = C.El a D′ pd
    t′ = pull-term (world-path F) t
    D-path : PathP (λ i → C.Ty (world-path G i) a) D A
    D-path = subst (λ D → PathP (λ i → C.Ty (world-path G i) a) D A) (sym ed)
      (symP (subst-filler (λ Γ → C.Ty Γ a) (sym (world-path G)) A))
    t-path : PathP (λ i → C.Tm (world-path F i)) t′ t
    t-path = symP (subst-filler C.Tm (sym (world-path F)) t)
    Guard : I → Set
    Guard i = C.tyOf (t-path i) ≡ (a , C.subTy (D-path i) (related d i))
    guard-family : Guard i0 ≡ Guard i1
    guard-family i = Guard i
    p′ : Guard i0
    p′ = transport (sym guard-family) pt
    p-path : PathP Guard p′ pt
    p-path = symP (transport-filler (sym guard-family) pt)
    make : Σ (S.Code (Frames.length G)) (λ code → S.Realizes (context G) code D′)
      → Result (C.pair σ t pt) F
    make (code , rd) = result
      (Frames.frame (suc (Frames.length G)) (S.extend (context G) a code D′ rd pd)
        (λ i → C.ext (world-path G i) (D-path i)))
      (C.pair (arrow d) t′ p′)
      (λ i → C.pair (related d i) (t-path i) (p-path i))
      (Represented.Extension.pair (context F) (context G) a code D′ rd pd
        (arrow d) t′ p′ (represented d) t-graph)
