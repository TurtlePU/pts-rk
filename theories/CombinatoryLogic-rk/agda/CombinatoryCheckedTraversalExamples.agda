{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCheckedTraversalExamples where

-- Distinct closed source programs compute to the same WHOLE public value.
-- Every annotation guard below is an independently derived original Typ.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import CatalogueBasis as Basis
import CatalogueStages as St
import CombinatoryAnnotatedCode as A
import CombinatoryNativeAnnotations as Ann
import CombinatoryInferredResult as Infer
import CombinatoryNormalTraversal as Run
import CombinatoryCheckedNormal as Checked
import CombinatoryNormalContexts as Context
import CombinatoryCheckedTraversal as Public
import NativeTyping as Native
import NativeSubstitution as Sub
import NativeConfluence as Confluence
import NativeCatalogueAtoms as Atom
import NativeCatalogueTelescope as Stage
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom

Γ₀ = Checked.from-context Context.empty-context
U₀ : T.Code zero
U₀ = T.universe zero
identity : T.Code zero
identity = T.atom (A.I1 zero)
E₁ : T.Code zero
E₁ = T.atom (A.stage (St.full (Basis.I1 zero) (fsuc fzero)))
E₂ : T.Code zero
E₂ = T.atom (A.stage (St.sort-tail (Basis.I1 zero) (fsuc fzero) (fsuc fzero) zero))
partial : T.Code zero
partial = T.application zero 1 U₀ E₁ identity U₀
input : T.Code zero
input = T.application zero zero U₀ E₂ partial (T.universe 3)

private
  he₁ : Native.Typ Native.empty (Ann.expand E₁) (Raw.pi (Raw.U zero) (Raw.U 1))
  he₁ = Stage.scheme-typed Native.empty (St.full (Basis.I1 zero) (fsuc fzero))
  he₂ : Native.Typ Native.empty (Ann.expand E₂) (Raw.pi (Raw.U zero) (Raw.U zero))
  he₂ = Stage.scheme-typed Native.empty (St.sort-tail (Basis.I1 zero) (fsuc fzero) (fsuc fzero) zero)
  hs₁ = Native.product (Native.universe zero)
    (Native.application (Sub.weakening he₁) (Native.lookup-var fzero))
  hs₂ = Native.product (Native.universe zero)
    (Native.application (Sub.weakening he₂) (Native.lookup-var fzero))
  hf₁ : Native.Typ Native.empty (Ann.expand identity) (Raw.pi (Raw.U zero) (Ann.opened E₁))
  hf₁ = Native.conversion (Atom.I1-typed Native.empty zero) hs₁
    (Native.beta-sym (Confluence.steps-beta (Raw.steps-pi Raw.done (Raw.next Raw.beta Raw.done))))
  hp : Native.Typ Native.empty (Ann.expand partial) (Raw.pi (Raw.U zero) (Raw.U zero))
  hp = Native.application (Atom.I1-typed Native.empty zero) (Native.universe zero)
  hf₂ : Native.Typ Native.empty (Ann.expand partial) (Raw.pi (Raw.U zero) (Ann.opened E₂))
  hf₂ = Native.conversion hp hs₂
    (Native.beta-sym (Confluence.steps-beta (Raw.steps-pi Raw.done (Raw.next Raw.beta Raw.done))))
  cp : Ann.Coherent Native.empty partial
  cp = Ann.application (Ann.universe zero) (Ann.atom (A.stage (St.full (Basis.I1 zero) (fsuc fzero))))
    (Ann.atom (A.I1 zero)) (Ann.universe zero) (Native.universe zero) he₁ hf₁ (Native.universe zero)

coherent : Ann.Coherent Native.empty input
coherent = Ann.application (Ann.universe zero)
  (Ann.atom (A.stage (St.sort-tail (Basis.I1 zero) (fsuc fzero) (fsuc fzero) zero)))
  cp (Ann.universe 3) (Native.universe zero) he₂ hf₂ (Native.universe 3)

other-history : Ann.Coherent Native.empty input
other-history = Ann.application (Ann.universe zero)
  (Ann.atom (A.stage (St.sort-tail (Basis.I1 zero) (fsuc fzero) (fsuc fzero) zero)))
  cp (Ann.universe 3) (Native.conversion (Native.universe zero) (Native.universe zero) Native.beta-refl)
  he₂ (Native.conversion hf₂ hs₂ Native.beta-refl) (Native.universe 3)

native-beta : Native.Beta (Ann.expand input) (Raw.U 3)
native-beta = Confluence.steps-beta (Atom.I1-beta zero (Raw.U zero) (Raw.U 3))

pure-beta : Run.execute (Checked.scope Γ₀) input ≡ Infer.universe 3
pure-beta = refl

whole-beta : Public.normalize Γ₀ input coherent ≡ Public.normalize Γ₀ (T.universe 3) (Ann.universe 3)
whole-beta = refl

whole-history : Public.normalize Γ₀ input coherent ≡ Public.normalize Γ₀ input other-history
whole-history = refl

whole-beta-other-history : Public.normalize Γ₀ input other-history ≡ Public.normalize Γ₀ (T.universe 3) (Ann.universe 3)
whole-beta-other-history = refl
