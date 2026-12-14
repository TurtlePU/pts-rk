{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalDistributionReadback where

open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import CombinatoryNormalAlgebra as N
import CombinatoryNormalRenaming as R
import CombinatoryNormalDistribution as D
import CombinatoryNormalDistributionFamilyProofs as FamilyProof
import CombinatoryNormalCatalogue as C
import CombinatoryNormalTemplates as TP
import CombinatoryPureRenaming as Pure
import NativeConfluence as Confluence
import NativeTyping as Native
import NativeCombinators as NC
import BoundedReduction as Raw

module Distribution (a b c : Nat) where
  open D.Distribution a b c
  open Family using (Ctype; A₃; ρCx; BxF)
  private module Forward = FamilyProof.Forward wf₂ A₂ Bx c
  private
    v0 : ∀ {n} → Native.Term (suc n)
    v0 = Raw.var fzero
    v1 : ∀ {n} → Native.Term (suc (suc n))
    v1 = Raw.var (fsuc fzero)
    v2 : ∀ {n} → Native.Term (suc (suc (suc n)))
    v2 = Raw.var (fsuc (fsuc fzero))
    shape : Native.Term 3 → Native.Term 4 → Native.Term 5 → Native.Term 3
    shape A B C = Raw.lam (Raw.pi A (Raw.pi B C))
      (Raw.lam (Raw.pi (Raw.shift A) (Raw.rename (Pure.lift fsuc) B))
        (Raw.lam (Raw.shift (Raw.shift A)) (Raw.app (Raw.app v2 v0) (Raw.app v1 v0))))

  abstract
    Ctype-exact : N.read-type Ctype ≡ Raw.pi v1 (Raw.pi (Raw.app v1 v0) (Raw.U c))
    Ctype-exact = cong (λ t → Raw.pi v1 (Raw.pi t (Raw.U c))) (C.Product.Bx-exact a b)
    A₃-exact : N.read-type A₃ ≡ v2
    A₃-exact = N.weaken-type-read Ctype A₂
    BxF-exact : N.read-type BxF ≡ Raw.app v2 v0
    BxF-exact = R.Along.read-type ρCx Bx ∙ cong (Raw.rename (Pure.lift fsuc)) (C.Product.Bx-exact a b)

    source-exact : Raw.lam (N.read-type U) (Raw.lam (N.read-type Btype) Forward.source) ≡ NC.S a b c
    source-exact = cong (Raw.lam (Raw.U a)) (cong (Raw.lam (Raw.pi v0 (Raw.U b)))
      (cong₂ Raw.lam Ctype-exact
        (λ i → shape (A₃-exact i) (BxF-exact i) (Forward.Cxy-exact i))))

    exact : N.read-term term ≡ NC.S a b c
    exact = sym (Confluence.normal-steps-identity (NC.S-normal {n = zero} a b c)
      (subst (λ t → Raw.Steps t (N.read-term term)) source-exact
        (TP.forward-bind U (TP.bind Btype Family.template) (Raw.lam (N.read-type Btype) Forward.source)
          (TP.forward-bind Btype Family.template Forward.source Forward.forward))))
