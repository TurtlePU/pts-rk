{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedDisplayedAlignment where

-- Actual source context paths determine the displayed finite environment.
-- This uses only the source constructor view and its set truncation.
open import PTSPrelude
import StrongCombinatory as C
import CombinatoryContextView as SourceView
import CombinatoryOriginalGraph as G
import CombinatoryDelayedDisplayedQuotation as Display
import CombinatoryDelayedDisplayedContexts as Context
import CombinatoryRankedExpansionContexts as Ranked

aligned : ∀ {n} {Ξ Ζ : Ranked.Context n} {Γ Δ : C.Con}
  {ν : G.Environment n Γ} {μ : G.Environment n Δ}
  → Display.ContextGraph Ξ Γ ν → Display.ContextGraph Ζ Δ μ → Γ ≡ Δ
  → _≡_ {A = Context.Package n} (Γ , ν) (Δ , μ)
aligned {zero} left right p = Context.view left ∙ sym (Context.view right)
aligned {suc n} left right p =
  let lv = Context.view left
      rv = Context.view right
      lp = fst lv
      rp = fst rv
      lc = fst (snd lv)
      rc = fst (snd rv)
      D = fst (snd (snd lv))
      E = fst (snd (snd rv))
      lpath = snd (snd (snd (snd lv)))
      rpath = snd (snd (snd (snd rv)))
      endpoint = sym (cong fst lpath) ∙ p ∙ cong fst rpath
      declaration = SourceView.extension D E endpoint
      parent-path = cong fst declaration
      parents = aligned lc rc parent-path
      compatible = C.setCon (fst lp) (fst rp) parent-path (cong fst parents)
      declarations = subst (λ q → PathP (λ i → C.RankedTy (q i)) (_ , D) (_ , E))
        compatible (λ i → snd (declaration i))
  in lpath ∙ (λ i → Context.extend (parents i) (snd (declarations i))) ∙ sym rpath
