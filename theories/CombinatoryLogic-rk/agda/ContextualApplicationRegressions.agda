{-# OPTIONS --cubical --safe --guardedness #-}
module ContextualApplicationRegressions where

-- Nonidentity substitutions in the independent contextual source.
open import PTSPrelude
open import NativeContextualApplication
import NominalContextualApplication as Sem
import NominalModel as Interface
import NominalModelApplication as Apps
import NativeNominalModel as NativeModel
import NativeNominalApplication as NativeApp
import BoundedReduction as Raw
open Raw using (fzero; fsuc)
import NormalizedNaturalModel as M
import NormalizedInference as I
import NormalizedFamilies as F
import NormalizedSubstitution as NS
import NativeTyping as Typing

ΓU : S.Con
ΓU = S.ext S.empty (S.U zero)

newest : S.Tm ΓU
newest = S.sndS S.id

instantiate : Nat → S.Sub S.empty ΓU
instantiate r = S.pair S.eps (S.univ r)
  (λ i → zero , sym (S.U-sub {S.empty} {S.empty} zero S.eps) i)

context-length : M.length (recCon ΓU) ≡ suc zero
context-length = refl

variable-code : I.body (recTm newest) ≡ Raw.var fzero
variable-code = refl

substitution-code : (r : Nat)
  → NS.sub-images (recSub (instantiate r)) fzero ≡ Raw.U r
substitution-code r = refl

projection-code : (r : Nat)
  → I.body (recTm (S.sndS (instantiate r))) ≡ Raw.U r
projection-code r = refl

-- Substitution is really applied to the open variable, not erased.
substituted-variable-code : (r : Nat)
  → I.body (recTm (S.subTm newest (instantiate r))) ≡ Raw.U r
substituted-variable-code r = refl

newest-guard : S.tyOf newest ≡ (zero , S.U zero)
newest-guard i = zero , S.U-sub {ΓU} {S.empty} zero
  (S.fstS {ΓU} {S.empty} {A = S.U zero} S.id) i

decoded-variable : S.Ty ΓU zero
decoded-variable = S.El zero newest newest-guard

decoded-variable-code : F.term (recTy decoded-variable) ≡ Raw.var fzero
decoded-variable-code = refl

decoded-substitution-code : (r : Nat)
  → F.term (recTy (S.subTy decoded-variable (instantiate r))) ≡ Raw.U r
decoded-substitution-code r = refl

ΓUx : S.Con
ΓUx = S.ext ΓU decoded-variable

dependent-context-code : M.context (recCon ΓUx)
  ≡ Typing.extend (Typing.extend Typing.empty (Raw.U zero)) (Raw.var fzero)
dependent-context-code = refl

-- Pairing in a dependent context, with its source guard derived by computation.
dependent-pair : S.Sub ΓUx ΓUx
dependent-pair = S.pair (S.fstS S.id) (S.sndS S.id) refl

dependent-newest-code : NS.sub-images (recSub dependent-pair) fzero
  ≡ Raw.var fzero
dependent-newest-code = refl

dependent-previous-code : NS.sub-images (recSub dependent-pair) (fsuc fzero)
  ≡ Raw.var (fsuc fzero)
dependent-previous-code = refl

dependent-variable-type-code : F.term
  (snd (M.tyOf {recCon ΓUx} (recTm (S.sndS {ΓUx} {ΓU} {A = decoded-variable} S.id))))
  ≡ Raw.var (fsuc fzero)
dependent-variable-type-code = refl

import NormalizedModelComprehension as C
open import Cubical.Foundations.Prelude using () renaming (I to Interval)

-- Generated source paths compute parametrically, then at the actual native instance.

-- The literal nested-to-composite equation computes to the action law.

nested-type-code : (r : Nat)
  → F.term (recTy (S.subTy (S.subTy decoded-variable (instantiate r))
      (S.eps {ΓU}))) ≡ Raw.U r
nested-type-code r = refl

composed-type-code : (r : Nat)
  → F.term (recTy (S.subTy decoded-variable
      (S.comp (instantiate r) (S.eps {ΓU})))) ≡ Raw.U r
composed-type-code r = refl

-- The unguarded term identity retains its literal computed-classifier path.

identity-universe-code : (r : Nat)
  → I.body (recTm (S.subTm (S.univ {S.empty} r) S.id)) ≡ Raw.U r
identity-universe-code r = refl

universe-substitution-code : (r s : Nat)
  → I.body (recTm (S.subTm (S.univ {ΓU} r) (instantiate s))) ≡ Raw.U r
universe-substitution-code r s = refl

-- Literal composition preserves both the source classifier path and native law.

nested-term-code : (r : Nat)
  → I.body (recTm (S.subTm (S.subTm newest (instantiate r))
      (S.eps {ΓU}))) ≡ Raw.U r
nested-term-code r = refl

composed-term-code : (r : Nat)
  → I.body (recTm (S.subTm newest
      (S.comp (instantiate r) (S.eps {ΓU})))) ≡ Raw.U r
composed-term-code r = refl

-- Reconstruction in a genuinely dependent telescope.
reconstructed-dependent-context : dependent-pair ≡ S.id
reconstructed-dependent-context = S.eta-pair S.id

-- Composition still evaluates the supplied, nonidentity substitution.
composed-instantiation-code : (r : Nat)
  → NS.sub-images (recSub (S.comp (instantiate r) (S.eps {ΓU}))) fzero ≡ Raw.U r
composed-instantiation-code r = refl

instantiation-composition : (r : Nat)
  → S.comp (instantiate r) (S.eps {ΓU})
    ≡ S.pair (S.comp S.eps (S.eps {ΓU}))
      (S.subTm (S.univ r) (S.eps {ΓU}))
      (cong (λ X → S.subRanked X (S.eps {ΓU}))
        (λ i → zero , sym (S.U-sub {S.empty} {S.empty} zero S.eps) i)
        ∙ (λ i → zero , S.ty-comp (S.U zero) S.eps (S.eps {ΓU}) i))
instantiation-composition r = S.pair-comp-derived S.eps (S.univ r)
  (λ i → zero , sym (S.U-sub {S.empty} {S.empty} zero S.eps) i) (S.eps {ΓU})

decoded-universe-code : (r : Nat)
  → F.term (recTy (S.El {ΓU} zero (S.univ r) (S.univType r))) ≡ Raw.U r
decoded-universe-code r = refl

decoded-universe-equation : (r : Nat)
  → recTy (S.El {ΓU} zero (S.univ r) (S.univType r)) ≡ recTy (S.U {ΓU} r)
decoded-universe-equation r = cong (recTy {ΓU}) (S.El-univ {ΓU} r)

substituted-decoding-code : (r : Nat)
  → F.term (recTy (S.El zero (S.subTm newest (instantiate r))
      (S.El-sub-guard zero newest newest-guard (instantiate r)))) ≡ Raw.U r
substituted-decoding-code r = refl

dependent-product-code : F.term (recTy (S.Pi (S.U {S.empty} zero) decoded-variable))
  ≡ Raw.pi (Raw.U zero) (Raw.var fzero)
dependent-product-code = refl

-- The outer type variable is replaced under a genuinely fresh product binder.
outer-family : S.Ty (S.ext ΓU (S.U zero)) zero
outer-family = S.subTy decoded-variable (S.fstS S.id)

substituted-product-code : (r : Nat)
  → F.term (recTy (S.subTy (S.Pi (S.U {ΓU} zero) outer-family) (instantiate r)))
    ≡ Raw.pi (Raw.U zero) (Raw.U r)
substituted-product-code r = refl

lifted-family-product-code : (r : Nat)
  → F.term (recTy (S.Pi (S.subTy (S.U {ΓU} zero) (instantiate r))
      (S.subTy outer-family (S.lift (instantiate r) (S.U zero)))))
    ≡ Raw.pi (Raw.U zero) (Raw.U r)
lifted-family-product-code r = refl


-- All previously checked path computations, now parametric in the ordinary
-- model and its application operation. Native instances follow below.
module ForModel (model : Interface.Model) where
  module B = Sem.ModelInterpret model
  module Target = Interface.Model model
  open B using (native-beta-fst; native-beta-snd)

  module Coherence (application : Apps.Application model) (composition : B.Composition) where
    module CoherenceSupport = B.Graph composition
    module G = CoherenceSupport.WithApplication application
  
    terminal-coherence : ∀ {Γ} (σ : S.Sub Γ S.empty)
      → cong (G.recSub {Γ} {S.empty}) (S.eta-empty σ) ≡ Target.eps-unique {G.recCon Γ} (G.recSub σ)
    terminal-coherence σ = refl
  
    left-unit-coherence : ∀ {Γ Δ} (σ : S.Sub Γ Δ)
      → cong (G.recSub {Γ} {Δ}) (S.id-left σ)
        ≡ B.Composition.left composition {G.recCon Γ} {G.recCon Δ} (G.recSub σ)
    left-unit-coherence σ = refl
  
    right-unit-coherence : ∀ {Γ Δ} (σ : S.Sub Γ Δ)
      → cong (G.recSub {Γ} {Δ}) (S.id-right σ)
        ≡ B.Composition.right composition {G.recCon Γ} {G.recCon Δ} (G.recSub σ)
    right-unit-coherence σ = refl
  
    associativity-coherence : ∀ {Γ Δ Θ Ξ}
      (σ : S.Sub Θ Ξ) (τ : S.Sub Δ Θ) (ν : S.Sub Γ Δ)
      → cong (G.recSub {Γ} {Ξ}) (S.assoc σ τ ν)
        ≡ B.Composition.assoc composition {G.recCon Γ} {G.recCon Δ} {G.recCon Θ} {G.recCon Ξ}
            (G.recSub σ) (G.recSub τ) (G.recSub ν)
    associativity-coherence σ τ ν = refl
  
    first-projection-coherence : ∀ {Γ Δ r} {A : S.Ty Δ r}
      (σ : S.Sub Γ Δ) (t : S.Tm Γ) (p : S.tyOf t ≡ (r , S.subTy A σ))
      → cong (G.recSub {Γ} {Δ}) (S.beta-fst {Γ} {Δ} {r} {A} σ t p)
        ≡ native-beta-fst {G.recCon Γ} {G.recCon Δ} {r} {G.recTy {Δ} {r} A}
            (G.recSub {Γ} {Δ} σ) (G.recTm {Γ} t) (G.pair-guard {Γ} {Δ} {r} A σ t p)
    first-projection-coherence σ t p = refl
  
    type-unit-coherence : ∀ {Γ r} (A : S.Ty Γ r)
      → cong (G.recTy {Γ} {r}) (S.ty-id A) ≡ CoherenceSupport.action-id {G.recCon Γ} {r} (G.recTy A)
    type-unit-coherence A = refl
  
    -- The second projection preserves every supplied source type path.
    module SecondProjection {Γ Δ r} {A : S.Ty Δ r}
      (σ : S.Sub Γ Δ) (t : S.Tm Γ) (p : S.tyOf t ≡ (r , S.subTy A σ))
      (q : (r , S.subTy A (S.fstS {Γ} {Δ} {r} {A}
        (S.pair {Γ} {Δ} {r} {A} σ t p))) ≡ S.tyOf t) where
  
      type-path-computes : cong (S.tyOf {Γ}) (S.beta-snd {Γ} {Δ} {r} {A} σ t p q) ≡ q
      type-path-computes = refl
  
      native-path-computes : (i : Interval)
        → G.recTm {Γ} (S.beta-snd {Γ} {Δ} {r} {A} σ t p q i)
        ≡ native-beta-snd {G.recCon Γ} {G.recCon Δ} {r} {G.recTy {Δ} {r} A}
            (G.recSub {Γ} {Δ} σ) (G.recTm {Γ} t) (G.pair-guard {Γ} {Δ} {r} A σ t p) i
      native-path-computes i = refl
  
    derived-projection-coherence : ∀ {Γ Δ r} {A : S.Ty Δ r}
      (σ : S.Sub Γ Δ) (t : S.Tm Γ) (p : S.tyOf t ≡ (r , S.subTy A σ))
      (i : Interval)
      → G.recTm {Γ} (S.beta-snd-derived {Γ} {Δ} {r} {A} σ t p i)
        ≡ native-beta-snd {G.recCon Γ} {G.recCon Δ} {r} {G.recTy {Δ} {r} A}
            (G.recSub {Γ} {Δ} σ) (G.recTm {Γ} t) (G.pair-guard {Γ} {Δ} {r} A σ t p) i
    derived-projection-coherence σ t p i = refl
  
    dependent-projection-beta : S.sndS {ΓUx} {ΓU} {A = decoded-variable} dependent-pair
      ≡ S.sndS {ΓUx} {ΓU} {A = decoded-variable} S.id
    dependent-projection-beta = S.beta-snd-derived {ΓUx} {ΓU} {A = decoded-variable}
      (S.fstS S.id) (S.sndS S.id) refl
  
    dependent-projection-type : Target.tyOf {G.recCon ΓUx}
        (G.recTm (S.sndS {ΓUx} {ΓU} {A = decoded-variable} dependent-pair))
      ≡ G.recRanked (S.tyOf (S.sndS {ΓUx} {ΓU} {A = decoded-variable} S.id))
    dependent-projection-type = cong (λ t → Target.tyOf {G.recCon ΓUx} (G.recTm {ΓUx} t))
      dependent-projection-beta
      ∙ G.type-preservation (S.sndS {ΓUx} {ΓU} {A = decoded-variable} S.id)
  
  module Actions (application : Apps.Application model) (composition : B.Composition) where
    module ActionsSupport = B.Graph composition
    module AG = ActionsSupport.WithApplication application
  
    type-composition-computes : ∀ {Γ Δ Θ r} (A : S.Ty Θ r)
      (σ : S.Sub Δ Θ) (τ : S.Sub Γ Δ) (i : Interval)
      → AG.recTy {Γ} {r} (S.ty-comp A σ τ i)
        ≡ B.Composition.type-compose composition
            {AG.recCon Γ} {AG.recCon Δ} {AG.recCon Θ} {r}
            (AG.recTy A) (AG.recSub σ) (AG.recSub τ) i
    type-composition-computes A σ τ i = refl
  
  module TermActions (application : Apps.Application model) (composition : B.Composition) where
    module TermActionsSupport = B.Graph composition
    module TG = TermActionsSupport.WithApplication application
  
    term-unit-type-computes : ∀ {Γ} (t : S.Tm Γ)
      → cong (S.tyOf {Γ}) (S.tm-id t)
        ≡ (λ i → fst (S.tyOf t) , S.ty-id (snd (S.tyOf t)) i)
    term-unit-type-computes t = refl
  
    term-unit-coherence : ∀ {Γ} (t : S.Tm Γ) (i : Interval)
      → TG.recTm {Γ} (S.tm-id t i)
        ≡ TermActionsSupport.action-tm-id {TG.recCon Γ} (TG.recTm t) i
    term-unit-coherence t i = refl
  
    universe-substitution-type-computes : ∀ {Γ Δ} (r : Nat) (σ : S.Sub Γ Δ)
      → cong (S.tyOf {Γ}) (S.univ-sub r σ)
        ≡ (λ i → zero , S.U-sub zero σ i)
    universe-substitution-type-computes r σ = refl
  
    universe-substitution-coherence : ∀ {Γ Δ} (r : Nat) (σ : S.Sub Γ Δ) (i : Interval)
      → TG.recTm {Γ} (S.univ-sub r σ i)
        ≡ TermActionsSupport.action-univ-sub {TG.recCon Γ} {TG.recCon Δ} (TG.recSub σ) r i
    universe-substitution-coherence r σ i = refl
  
  module TermComposition (application : Apps.Application model) (composition : B.Composition) where
    module TermCompositionSupport = B.Graph composition
    module CG = TermCompositionSupport.WithApplication application
  
    term-composition-type-computes : ∀ {Γ Δ Θ} (t : S.Tm Θ)
      (σ : S.Sub Δ Θ) (τ : S.Sub Γ Δ)
      → cong (S.tyOf {Γ}) (S.tm-comp t σ τ)
        ≡ (λ i → fst (S.tyOf t) , S.ty-comp (snd (S.tyOf t)) σ τ i)
    term-composition-type-computes t σ τ = refl
  
    term-composition-coherence : ∀ {Γ Δ Θ} (t : S.Tm Θ)
      (σ : S.Sub Δ Θ) (τ : S.Sub Γ Δ) (i : Interval)
      → CG.recTm {Γ} (S.tm-comp t σ τ i)
        ≡ TermCompositionSupport.action-tm-comp {CG.recCon Γ} {CG.recCon Δ} {CG.recCon Θ}
            (CG.recTm t) (CG.recSub σ) (CG.recSub τ) i
    term-composition-coherence t σ τ i = refl
  
module NativeProperties = ForModel NativeModel.native
module NativeCoherence = NativeProperties.Coherence NativeApp.native (Sem.ModelInterpret.standard NativeModel.native)
open NativeCoherence public
module NativeActions = NativeProperties.Actions NativeApp.native (Sem.ModelInterpret.standard NativeModel.native)
open NativeActions public
module NativeTermActions = NativeProperties.TermActions NativeApp.native (Sem.ModelInterpret.standard NativeModel.native)
open NativeTermActions public
module NativeTermComposition = NativeProperties.TermComposition NativeApp.native (Sem.ModelInterpret.standard NativeModel.native)
open NativeTermComposition public
