{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCanonicalRealization where

-- Finite template construction with actual source values.  Native premises
-- concern the uncompiled template; every compiled program is typed forward
-- from its constructed realization, never by inverse subject reduction.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import StrongCombinatory as C
import AnnotatedCombinatorySource as Annotated
import CombinatoryAnnotatedBracket as Compiler
import CombinatoryCanonicalAtoms as Programs
import CombinatoryRealizedAlgebra as Realized
import CombinatoryBracketCorrectness as Bracket
import CombinatoryForwardBinders as Forward
import CombinatoryRealizationNaturality as Natural
import CombinatoryRealizationRawSoundness as Sound
import CombinatorySourceRetyping as Retyping
import CombinatoryCoherentRealization as Coherent
import CombinatoryNativeAnnotations as Ann
import CombinatoryStrongDeductionSound as Expand
import NativeTyping as N
import NativeSubstitution as Sub
import NativePreservation as Pres
import NativeAlgebra as Algebra
import NativeConfluence as Conf
import DependentCombinatoryReadback as Read
import CatalogueStages as St
import BoundedReduction as R
private module S = Annotated.CatalogueSource
module Build (readout : Sound.Readout)
  (context-extension : ∀ {n} (Ω : S.Context n) (r : Nat) (D : S.Code n)
    (v : C.Tm (S.world Ω)) (rv : S.Realizes Ω D v) (pv : C.tyOf v ≡ (zero , C.U r))
    → Sound.Readout.context readout (S.extend Ω r D v rv pv)
      ≡ N.extend (Sound.Readout.context readout Ω) (Sound.Readout.subject readout Ω v)) where
  private module I = Sound.Readout readout
  private module Meaning = Sound.Interpret readout
  private module Typed = Retyping.Interpret readout
  private module Recover = Coherent.Interpret readout

  record Frame {n : Nat} (Γ : N.Context n) (δ : Compiler.Context n) : Set where
    constructor frame
    field
      source : S.Context n
      declarations : S.declaration source ≡ δ
      variables : (i : Fin n) → N.Typ (I.context source) (R.var i) (N.lookup Γ i)

  record Checked {n : Nat} {Γ : N.Context n} {δ : Compiler.Context n}
    (F : Frame Γ δ) (code : S.Code n) (target : N.Term n) : Set where
    constructor checked
    field
      value : C.Tm (S.world (Frame.source F))
      realizes : S.Realizes (Frame.source F) code value
      forward : R.Steps (Ann.expand code) target

  empty : Frame N.empty Programs.empty
  empty = frame S.empty (funExt λ ()) (λ ())

  universe : ∀ {n} {Γ : N.Context n} {δ} (F : Frame Γ δ) i
    → Checked F (S.universe i) (R.U i)
  universe F i = checked (C.univ i) (S.universe-code i) R.done

  free : ∀ {n} {Γ : N.Context n} {δ} (F : Frame Γ δ) (i : Fin n)
    → Checked F (S.var i) (R.var i)
  free F i = checked (S.environment (Frame.source F) i) (S.variable-code i) R.done

  recode : ∀ {n} {Γ : N.Context n} {δ} {F : Frame Γ δ} {s t : S.Code n} {u}
    → s ≡ t → Checked F s u → Checked F t u
  recode p (checked v rv q) = checked v (subst (λ t → S.Realizes _ t v) p rv)
    (subst (λ t → R.Steps (Ann.expand t) _) p q)

  retarget : ∀ {n} {Γ : N.Context n} {δ} {F : Frame Γ δ} {s : S.Code n} {t u}
    → t ≡ u → Checked F s t → Checked F s u
  retarget p (checked v rv q) = checked v rv (subst (R.Steps _) p q)

  abstract
    retype : ∀ {n} {Γ : N.Context n} {δ} {F : Frame Γ δ} {s : S.Code n} {t T}
      → Checked F s t → N.Typ Γ t T → N.Typ (I.context (Frame.source F)) (Ann.expand s) T
    retype {F = F} q h =
      let raw = Meaning.input-of (Checked.realizes q)
          hn = Sub.typed-identity (Frame.variables F) h
          sorted = Pres.type-correct (I.wellformed (Frame.source F)) hn
      in N.conversion (Sound.Input.typed raw) (snd sorted)
        (Pres.type-stability (I.wellformed (Frame.source F)) (Sound.Input.typed raw) hn
          (Conf.steps-beta (Checked.forward q)))

    type : ∀ {n r} {Γ : N.Context n} {δ} {F : Frame Γ δ} {s : S.Code n} {t}
      → Checked F s t → N.Typ Γ t (R.U r) → Realized.Type (Frame.source F) r s
    type q h = Typed.type (Checked.realizes q) (retype q h)
  module Extend {n a : Nat} {Γ : N.Context n} {δ : Compiler.Context n}
    (F : Frame Γ δ) {D : S.Code n} {d : N.Term n}
    (q : Checked F D d) (hd : N.Typ Γ d (R.U a)) where
    A = type q hd
    Ω = Frame.source F
    extended = Realized.extend A
    private
      v = Realized.Type.value A
      rv = Realized.Type.realizes A
      pv = Realized.Type.sorted A
      hd′ = Sub.typed-identity (Frame.variables F) hd
      agrees : N.Beta d (I.subject Ω v)
      agrees = N.beta-trans (N.beta-sym (Conf.steps-beta (Checked.forward q)))
        (Meaning.Result.agrees (Meaning.realize rv))
      context-path : I.context extended ≡ N.extend (I.context Ω) (I.subject Ω v)
      context-path = context-extension Ω a D v rv pv
      variable-images : (i : Fin (suc n))
        → N.Typ (N.extend (I.context Ω) (I.subject Ω v)) (R.var i) (N.lookup (N.extend Γ d) i)
      variable-images i = Algebra.fin-cases
        (λ i → N.Typ (N.extend (I.context Ω) (I.subject Ω v)) (R.var i) (N.lookup (N.extend Γ d) i)) i
        (N.conversion (N.lookup-var fzero) (Sub.weakening hd′)
          (Algebra.beta-rename fsuc (N.beta-sym agrees)))
        (λ j → Sub.weakening (Frame.variables F j))
      declaration-path : S.declaration extended ≡ Programs.extend δ a D
      declaration-path = funExt λ i → St.fin-cases
        (λ i → S.declaration extended i ≡ Programs.extend δ a D i) i refl
        (λ j → cong (λ q → fst q , S.rename fsuc (snd q))
          (cong (λ δ → δ j) (Frame.declarations F)))
    frame′ : Frame (N.extend Γ d) (Programs.extend δ a D)
    frame′ = frame extended declaration-path
      (λ i → subst (λ Δ → N.Typ Δ (R.var i) (N.lookup (N.extend Γ d) i))
        (sym context-path) (variable-images i))

  weaken : ∀ {n a} {Γ : N.Context n} {δ} (F : Frame Γ δ) {D d}
    (qd : Checked F D d) (hd : N.Typ Γ d (R.U a)) {s t}
    → Checked F s t → Checked (Extend.frame′ F qd hd) (S.rename fsuc s) (R.shift t)
  weaken F qd hd {s} q = checked _
    (Natural.Catalogue.weaken-realizes (Frame.source F) _ _ _
      (Realized.Type.realizes (type qd hd)) (Realized.Type.sorted (type qd hd)) (Checked.realizes q))
    (subst (λ u → R.Steps u _) (sym (Expand.expand-rename fsuc s))
      (Read.rename-steps fsuc (Checked.forward q)))

  module Binder {n a} {Γ : N.Context n} {δ} (F : Frame Γ δ) {D d}
    (qd : Checked F D d) (hd : N.Typ Γ d (R.U a)) where
    private
      A = type qd hd
      Ω = Frame.source F
      module Compile = Bracket.InContext Ω a D (Realized.Type.value A)
        (Realized.Type.realizes A) (Realized.Type.sorted A)
    extended = Extend.frame′ F qd hd
    abstract
      function : ∀ {body t} → Checked extended body t
        → Checked F (Compiler.compile-fixed δ a D body) (R.lam d t)
      function {body} q = recode
        (cong (λ δ → Compiler.compile-fixed δ a D body) (Frame.declarations F))
        (checked (Compile.Result.value output) (Compile.Result.realizes output)
          (R.steps-trans (Forward.compile-forward Ω a D body)
            (R.steps-lam (Checked.forward qd) (Checked.forward q))))
        where
        output : Compile.Result body (Checked.value q)
        output = Compile.compile (Checked.realizes q)
      product : ∀ {b body t} (q : Checked extended body t)
        → N.Typ (N.extend Γ d) t (R.U b)
        → Checked F (Programs.product δ a b D body) (R.pi d t)
      product {b} {body} q ht = recode
        (cong (λ δ → Programs.product δ a b D body) (Frame.declarations F))
        (checked (Realized.Type.value output) (Realized.Type.realizes output)
          (R.steps-trans (Forward.product-forward Ω a b D body)
            (R.steps-pi (Checked.forward qd) (Checked.forward q))))
        where
        output : Realized.Type Ω (max (suc a) b) (Programs.product (S.declaration Ω) a b D body)
        output = Realized.Product.product A (type q ht)
  module Application {n} {Γ : N.Context n} {δ} (F : Frame Γ δ) (a b : Nat)
    {D E f x : S.Code n} {d e v u : N.Term n}
    (qd : Checked F D d) (qe : Checked F E e) (qf : Checked F f v) (qx : Checked F x u)
    (hd : N.Typ Γ d (R.U a)) (he : N.Typ Γ e (R.pi d (R.U b)))
    (hf : N.Typ Γ v (R.pi d (R.app (R.shift e) (R.var fzero))))
    (hx : N.Typ Γ u d) where
    private
      Ω = Frame.source F
      hd′ = retype qd hd
      he′ : N.Typ (I.context Ω) (Ann.expand E) (R.pi (Ann.expand D) (R.U b))
      he′ = N.conversion (retype qe he) (N.product hd′ (N.universe b))
        (Algebra.beta-pi (N.beta-sym (Conf.steps-beta (Checked.forward qd))) N.beta-refl)
      opened-sorted : N.Typ (N.extend (I.context Ω) (Ann.expand D)) (Ann.opened E) (R.U b)
      opened-sorted = N.application (Sub.weakening he′) (N.lookup-var fzero)
      hf′ : N.Typ (I.context Ω) (Ann.expand f) (R.pi (Ann.expand D) (Ann.opened E))
      hf′ = N.conversion (retype qf hf) (N.product hd′ opened-sorted)
        (Algebra.beta-pi (N.beta-sym (Conf.steps-beta (Checked.forward qd)))
          (Algebra.beta-app (Algebra.beta-rename fsuc (N.beta-sym (Conf.steps-beta (Checked.forward qe)))) N.beta-refl))
      hx′ = N.conversion (retype qx hx) hd′ (N.beta-sym (Conf.steps-beta (Checked.forward qd)))
      module Out = Recover.Application Ω a b D E f x (Checked.value qd) (Checked.value qe)
        (Checked.value qf) (Checked.value qx) (Checked.realizes qd) (Checked.realizes qe)
        (Checked.realizes qf) (Checked.realizes qx) hd′ he′ hf′ hx′
    abstract
      result : Checked F (S.application a b D E f x) (R.app v u)
      result = checked Out.value Out.realizes (R.steps-app (Checked.forward qf) (Checked.forward qx))
  module FamilyApplication {n} {Γ : N.Context n} {δ} (F : Frame Γ δ) (a b : Nat)
    {D E f x : S.Code n} {d e v u : N.Term n} {B : N.Term (suc n)}
    (qd : Checked F D d) (qe : Checked F E e) (qf : Checked F f v) (qx : Checked F x u)
    (hd : N.Typ Γ d (R.U a)) (he : N.Typ Γ e (R.pi d (R.U b)))
    (hf : N.Typ Γ v (R.pi d B)) (hx : N.Typ Γ u d)
    (pe : R.Steps e (R.lam d B)) where
    private
      hf′ = N.conversion hf (N.product hd (N.application (Sub.weakening he) (N.lookup-var fzero)))
        (Algebra.beta-pi N.beta-refl (N.beta-sym (Conf.steps-beta (Forward.opened pe))))
    abstract
      result : Checked F (S.application a b D E f x) (R.app v u)
      result = Application.result F a b qd qe qf qx hd he hf′ hx
  module TypeApplication {n} {Γ : N.Context n} {δ} (F : Frame Γ δ) (a r : Nat)
    {D f x : S.Code n} {d v u : N.Term n}
    (qd : Checked F D d) (qf : Checked F f v) (qx : Checked F x u)
    (hd : N.Typ Γ d (R.U a)) (hf : N.Typ Γ v (R.pi d (R.U r))) (hx : N.Typ Γ u d) where
    private
      module B = Binder F qd hd
      qe = B.function (universe B.extended r)
    abstract
      result : Checked F (Programs.WithBuilder.type-app Compiler.compile-fixed Programs.product δ a r D f x) (R.app v u)
      result = FamilyApplication.result F a zero qd qe qf qx hd
        (N.abstraction hd (N.universe r)) hf hx R.done
module Opaque (readout : Sound.Readout)
  (context-extension : ∀ {n} (Ω : S.Context n) (r : Nat) (D : S.Code n)
    (v : C.Tm (S.world Ω)) (rv : S.Realizes Ω D v) (pv : C.tyOf v ≡ (zero , C.U r))
    → Sound.Readout.context readout (S.extend Ω r D v rv pv)
      ≡ N.extend (Sound.Readout.context readout Ω) (Sound.Readout.subject readout Ω v))
  (build : Programs.FunctionBuilder) (make-product : Programs.ProductBuilder)
  (build-agrees : ∀ {n} (δ : Compiler.Context n) a D t → build δ a D t ≡ Compiler.compile-fixed δ a D t)
  (product-agrees : ∀ {n} (δ : Compiler.Context n) a b D t → make-product δ a b D t ≡ Programs.product δ a b D t)
  where
  private module Base = Build readout context-extension
  open Base public using (Frame; Checked; empty; universe; free; recode; retarget; retype; type; weaken)
  module Binder {n a} {Γ : N.Context n} {δ} (F : Frame Γ δ) {D d}
    (qd : Checked F D d) (hd : N.Typ Γ d (R.U a)) where
    extended = Base.Binder.extended F qd hd
    abstract
      function : ∀ {body t} → Checked extended body t
        → Checked F (build δ a D body) (R.lam d t)
      function {body} q = recode (sym (build-agrees δ a D body)) (Base.Binder.function F qd hd q)
      product : ∀ {b body t} (q : Checked extended body t)
        → N.Typ (N.extend Γ d) t (R.U b)
        → Checked F (make-product δ a b D body) (R.pi d t)
      product {b} {body} q ht = recode (sym (product-agrees δ a b D body)) (Base.Binder.product F qd hd q ht)
  module TypeApplication {n} {Γ : N.Context n} {δ} (F : Frame Γ δ) (a r : Nat)
    {D f x : S.Code n} {d v u : N.Term n}
    (qd : Checked F D d) (qf : Checked F f v) (qx : Checked F x u)
    (hd : N.Typ Γ d (R.U a)) (hf : N.Typ Γ v (R.pi d (R.U r))) (hx : N.Typ Γ u d) where
    abstract
      result : Checked F (Programs.WithBuilder.type-app build make-product δ a r D f x) (R.app v u)
      result = recode (cong (λ E → S.application a zero D E f x)
        (sym (build-agrees δ a D (S.universe r))))
        (Base.TypeApplication.result F a r qd qf qx hd hf hx)
