{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCanonicalSFifth where

-- The fixed fifth-domain template is realized by its actual compiler calls.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CombinatoryCanonicalRealization as Builder
import CombinatoryCanonicalAtoms as Atoms
import CombinatoryCanonicalStages as Stages
import CombinatoryAnnotatedBracket as Compiler
import CombinatoryNativeAnnotations as Ann
import CombinatoryRealizationRawSoundness as Sound
import AnnotatedCombinatorySource as Annotated
import StrongCombinatory as C
import NativeStrongReadout as Readout
import NativeTyping as N
import NativeCombinators as NC
import NativeCatalogueTelescope as Telescope
import NativeSubstitution as Sub
import BoundedReduction as R
import CatalogueBasis as Basis
import CatalogueStages as St
private module S = Annotated.CatalogueSource

fifth : (a b c : Nat) → Fin 6 → St.Scheme
fifth a b c e = St.domain-prefix (Basis.S a b c)
  (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) e

scheme : Nat → Nat → Nat → St.Scheme
scheme a b c = St.domain-prefix (Basis.S a b c)
  (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))

module With (readout : Sound.Readout)
  (context-extension : ∀ {n} (Ω : S.Context n) (r : Nat) (D : S.Code n)
    (v : C.Tm (S.world Ω)) (rv : S.Realizes Ω D v) (pv : C.tyOf v ≡ (zero , C.U r))
    → Sound.Readout.context readout (S.extend Ω r D v rv pv)
      ≡ N.extend (Sound.Readout.context readout Ω) (Sound.Readout.subject readout Ω v))
  (build : Atoms.FunctionBuilder) (make-product : Atoms.ProductBuilder)
  (build-agrees : ∀ {n} (δ : Compiler.Context n) a D t → build δ a D t ≡ Compiler.compile-fixed δ a D t)
  (product-agrees : ∀ {n} (δ : Compiler.Context n) a b D t → make-product δ a b D t ≡ Atoms.product δ a b D t)
  (a b c : Nat) where
  private
    module Raw = Builder.Build readout context-extension
    module B = Builder.Opaque readout context-extension build make-product build-agrees product-agrees
    module D = Atoms.WithBuilder.Distribution build make-product a b c
    module T = NC.STelescope N.empty a b c
  f0 = B.empty
  ua = B.universe f0 a
  f1 = Raw.Extend.frame′ f0 ua (N.universe a)
  ax1 = B.free f1 fzero
  module ABinder = B.Binder f1 ax1 (N.lookup-var fzero)
  btype : B.Checked f1 D.Btype T.BCode
  btype = ABinder.product (B.universe ABinder.extended b) (N.universe b)
  f2 = Raw.Extend.frame′ f1 btype T.BCode-sorted
  ax2 = B.free f2 (fsuc fzero)
  module CX = B.Binder f2 ax2 (N.lookup-var (fsuc fzero))
  fx2 = CX.extended
  bxC : B.Checked fx2 D.BxC (R.app (R.var (fsuc fzero)) (R.var fzero))
  bxC = B.TypeApplication.result fx2 a b (B.free fx2 (fsuc (fsuc fzero)))
    (B.free fx2 (fsuc fzero)) (B.free fx2 fzero)
    (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var (fsuc fzero)) (N.lookup-var fzero)
  hbxC = N.application {Γ = T.ΓABx} (N.lookup-var (fsuc fzero)) (N.lookup-var fzero)
  module CBinder = B.Binder fx2 bxC hbxC
  cbody = CBinder.product (B.universe CBinder.extended c) (N.universe c)
  cfamily = CX.function cbody
  ctype : B.Checked f2 D.Ctype T.CCode
  ctype = CX.product {b = suc b} {body = D.Cbody}
    {t = R.pi (R.app (R.var (fsuc fzero)) (R.var fzero)) (R.U c)} cbody
    (N.product hbxC (N.universe c))
  f3 = Raw.Extend.frame′ f2 ctype T.CCode-sorted
  ax3 = B.free f3 (fsuc (fsuc fzero))
  module FX = B.Binder f3 ax3 (N.lookup-var (fsuc (fsuc fzero)))
  fx3 = FX.extended
  bxF : B.Checked fx3 D.BxF (R.app (R.var (fsuc (fsuc fzero))) (R.var fzero))
  bxF = B.TypeApplication.result fx3 a b (B.free fx3 (fsuc (fsuc (fsuc fzero))))
    (B.free fx3 (fsuc (fsuc fzero))) (B.free fx3 fzero)
    (N.lookup-var (fsuc (fsuc (fsuc fzero)))) (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var fzero)
  hbxF = N.application {Γ = T.ΓABCx} (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var fzero)
  cf3 = B.weaken f2 ctype T.CCode-sorted cfamily
  cfx = B.weaken f3 ax3 (N.lookup-var (fsuc (fsuc fzero))) cf3
  hcf = N.abstraction {Γ = T.ΓAB} (N.lookup-var (fsuc fzero))
    (N.product (N.application (N.lookup-var (fsuc fzero)) (N.lookup-var fzero)) (N.universe c))
  cxF : B.Checked fx3 D.CxF (R.app (R.var (fsuc fzero)) (R.var fzero))
  cxF = Raw.FamilyApplication.result fx3 a (suc b)
    (B.free fx3 (fsuc (fsuc (fsuc fzero)))) cfx (B.free fx3 (fsuc fzero)) (B.free fx3 fzero)
    (N.lookup-var (fsuc (fsuc (fsuc fzero)))) (Sub.weakening (Sub.weakening hcf))
    (N.lookup-var (fsuc fzero)) (N.lookup-var fzero) R.done
  module FXY = B.Binder fx3 bxF hbxF
  fxy = FXY.extended
  bxFw = B.weaken fx3 bxF hbxF bxF
  cxFw = B.weaken fx3 bxF hbxF cxF
  cxyF : B.Checked fxy D.CxyF (R.app (R.app (R.var (fsuc (fsuc fzero))) (R.var (fsuc fzero))) (R.var fzero))
  cxyF = B.TypeApplication.result fxy b c bxFw cxFw (B.free fxy fzero)
    (Sub.weakening hbxF) T.CxWeak-guard (N.lookup-var fzero)
  hcxy = N.application {Γ = T.ΓABCxy} T.CxWeak-guard (N.lookup-var fzero)
  fbody = FXY.product cxyF hcxy
  ftype : B.Checked f3 D.Ftype T.F
  ftype = FX.product fbody (N.product hbxF hcxy)
  f4 = Raw.Extend.frame′ f3 ftype T.F-sorted
  ax4 = B.free f4 (fsuc (fsuc (fsuc fzero)))
  module GX = B.Binder f4 ax4 (N.lookup-var (fsuc (fsuc (fsuc fzero))))
  fx4 = GX.extended
  bxG : B.Checked fx4 D.BxG (R.app (R.var (fsuc (fsuc (fsuc fzero)))) (R.var fzero))
  bxG = B.TypeApplication.result fx4 a b (B.free fx4 (fsuc (fsuc (fsuc (fsuc fzero)))))
    (B.free fx4 (fsuc (fsuc (fsuc fzero)))) (B.free fx4 fzero)
    (N.lookup-var (fsuc (fsuc (fsuc (fsuc fzero)))))
    (N.lookup-var (fsuc (fsuc (fsuc fzero)))) (N.lookup-var fzero)
  gtype : B.Checked f4 D.Gtype T.G
  gtype = GX.product bxG (N.application (N.lookup-var (fsuc (fsuc (fsuc fzero)))) (N.lookup-var fzero))
  module GBinder = B.Binder f4 gtype T.G-sorted
  f5 = GBinder.extended
  body5 = B.free f5 (fsuc (fsuc (fsuc (fsuc fzero))))
  body4 = GBinder.function body5
  body3 = B.Binder.function f3 ftype T.F-sorted body4
  body2 = B.Binder.function f2 ctype T.CCode-sorted body3
  body1 = B.Binder.function f1 btype T.BCode-sorted body2
  result : B.Checked f0 (Stages.WithBuilder.stage build make-product (scheme a b c)) (Telescope.subject (scheme a b c))
  result = B.Binder.function f0 ua (N.universe a) body1

  hp5 = N.lookup-var {Γ = T.ΓABCfg} (fsuc (fsuc (fsuc (fsuc fzero))))
  p4 = GBinder.product body5 hp5
  hp4 = N.product T.G-sorted hp5
  p3 = B.Binder.product f3 ftype T.F-sorted p4 hp4
  hp3 = N.product T.F-sorted hp4
  p2 = B.Binder.product f2 ctype T.CCode-sorted p3 hp3
  hp2 = N.product T.CCode-sorted hp3
  p1 = B.Binder.product f1 btype T.BCode-sorted p2 hp2
  hp1 = N.product T.BCode-sorted hp2
  p0 = B.Binder.product f0 ua (N.universe a) p1 hp1
  e1 = B.Binder.function f0 ua (N.universe a) p1
  e2 = B.Binder.function f0 ua (N.universe a)
    (B.Binder.function f1 btype T.BCode-sorted p2)
  e3 = B.Binder.function f0 ua (N.universe a)
    (B.Binder.function f1 btype T.BCode-sorted
      (B.Binder.function f2 ctype T.CCode-sorted p3))
  e4 = B.Binder.function f0 ua (N.universe a)
    (B.Binder.function f1 btype T.BCode-sorted
      (B.Binder.function f2 ctype T.CCode-sorted
        (B.Binder.function f3 ftype T.F-sorted p4)))
  exposed : (e : Fin 6)
    → B.Checked f0 (Stages.WithBuilder.stage build make-product (fifth a b c e))
      (Telescope.subject (fifth a b c e))
  exposed e = St.fin-cases
    (λ e → B.Checked f0 (Stages.WithBuilder.stage build make-product (fifth a b c e))
      (Telescope.subject (fifth a b c e))) e p0 (λ e → St.fin-cases
    (λ e → B.Checked f0 (Stages.WithBuilder.stage build make-product (fifth a b c (fsuc e)))
      (Telescope.subject (fifth a b c (fsuc e)))) e e1 (λ e → St.fin-cases
    (λ e → B.Checked f0 (Stages.WithBuilder.stage build make-product (fifth a b c (fsuc (fsuc e))))
      (Telescope.subject (fifth a b c (fsuc (fsuc e))))) e e2 (λ e → St.fin-cases
    (λ e → B.Checked f0 (Stages.WithBuilder.stage build make-product (fifth a b c (fsuc (fsuc (fsuc e)))))
      (Telescope.subject (fifth a b c (fsuc (fsuc (fsuc e)))))) e e3 (λ e → St.fin-cases
    (λ e → B.Checked f0 (Stages.WithBuilder.stage build make-product (fifth a b c (fsuc (fsuc (fsuc (fsuc e))))))
      (Telescope.subject (fifth a b c (fsuc (fsuc (fsuc (fsuc e))))))) e e4 (λ e → St.fin-cases
    (λ e → B.Checked f0 (Stages.WithBuilder.stage build make-product (fifth a b c (fsuc (fsuc (fsuc (fsuc (fsuc e)))))))
      (Telescope.subject (fifth a b c (fsuc (fsuc (fsuc (fsuc (fsuc e)))))))) e result (λ ()))))))

  abstract
    typed : (e : Fin 6) → N.Typ N.empty
      (Ann.expand (Stages.WithBuilder.stage build make-product (fifth a b c e)))
      (Telescope.declared-type (fifth a b c e))
    typed e = Sub.typed-identity (λ ())
      (B.retype (exposed e) (Telescope.scheme-typed N.empty (fifth a b c e)))
    forward : (e : Fin 6) → R.Steps
      (Ann.expand (Stages.WithBuilder.stage build make-product (fifth a b c e)))
      (Telescope.subject (fifth a b c e))
    forward e = B.Checked.forward (exposed e)

module Actual (a b c : Nat) where
  open With Readout.readout Readout.context-extension Compiler.compile-fixed Atoms.product
    (λ δ a D t → refl) (λ δ a b D t → refl) a b c public using (typed; forward)
