{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedDisplayedArities where

-- Context equality is complete even for independently chosen representation
-- arities. Their common scope is DERIVED from actual source context equality.
open import PTSPrelude
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Foundations.Prelude using (J; substRefl)
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT
import StrongCombinatory as C
import CombinatoryContextView as View
import CombinatoryOriginalGraph as G
import CombinatoryRankedExpansionContexts as Ranked
import CombinatoryDelayedSyntax as D
import CombinatoryDelayedDirectCertificates as Direct
import CombinatoryDelayedDisplayedQuotation as Display
import CombinatoryDelayedDisplayedCorrespondence as Same
import CombinatoryOriginalOperationReadout as Operations
import CombinatoryRealizationRawSoundness as Sound
import NominalOperations as N
private variable n m : Nat

graph-length : ∀ {n Γ} {Ξ : Ranked.Context n} {ν : G.Environment n Γ}
  → Display.ContextGraph Ξ Γ ν → View.length Γ ≡ n
graph-length Display.empty = refl
graph-length (Display.extend c D g) = cong suc (graph-length c)

Item : Nat → Set
Item n = Σ (D.Context n) (λ Γ → Direct.Good Γ × Display.Context Γ)
code : Item n → D.Context n
code = fst
certificate : (i : Item n) → Direct.Good (code i)
certificate i = fst (snd i)
value : (i : Item n) → Display.Context (code i)
value i = snd (snd i)
world : Item n → C.Con
world i = Display.Context.world (value i)
arity : (i : Item n) → View.length (world i) ≡ n
arity i = graph-length (Display.Context.graph (value i))

move : n ≡ m → Item n → Item m
move = subst Item
move-world : (p : n ≡ m) (i : Item n) → world (move p i) ≡ world i
move-world {n} p i = J (λ m p → world (move p i) ≡ world i)
  (cong world (substRefl {B = Item} i)) p

Point : Set
Point = Σ Nat Item
Equation : Point → Point → Set
Equation a b = Σ (fst a ≡ fst b) (λ p → Direct.ContextEq (code (move p (snd a))) (code (snd b)))

module Interpret (operations : Operations.Operations) (readout : Sound.Readout)
  (scoped : Operations.Scoped operations readout)
  (empty-image : Operations.Operations.Relation operations C.empty N.ε) where
  private module Equal = Same.Interpret operations readout scoped empty-image

  preserves : (a b : Point) → Equation a b → world (snd a) ≡ world (snd b)
  preserves a b (p , e) = sym (move-world p (snd a)) ∙
    Iso.fun (Equal.contexts (value (move p (snd a))) (value (snd b))
      (certificate (move p (snd a))) (certificate (snd b))) PT.∣ e ∣₁

  reflects : (a b : Point) → world (snd a) ≡ world (snd b) → ∥ Equation a b ∥₁
  reflects a b e =
    let p = sym (arity (snd a)) ∙ cong View.length e ∙ arity (snd b)
        old = move p (snd a)
        q = move-world p (snd a) ∙ e
    in PT.map (λ h → p , h)
      (Iso.inv (Equal.contexts (value old) (value (snd b)) (certificate old) (certificate (snd b))) q)

  correspondence : (a b : Point) → Iso ∥ Equation a b ∥₁ (world (snd a) ≡ world (snd b))
  correspondence a b = iso (PT.rec (C.setCon _ _) (preserves a b)) (reflects a b)
    (λ _ → C.setCon _ _ _ _) (λ _ → squash₁ _ _)
