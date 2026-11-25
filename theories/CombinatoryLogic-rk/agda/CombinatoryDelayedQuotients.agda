{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedQuotients where

-- External set quotients of the finite indexed certificate presentation.
-- This is deliberately separate from native Church certificate elimination:
-- no equality of native Church functions and no native no-junk principle is
-- used. Context transport below acts on literal indexed fibres.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Data.Nat.Base using (_+_)
import Cubical.HITs.SetQuotients as Q
import ChurchRuleSyntax as R
import ChurchRuleExtension as Extension
import CombinatoryDataTree as D
import CombinatoryDelayedPointRules as Points
import CombinatoryDelayedRepresentationRules as Representation
import CombinatoryDelayedLawRules as Laws
open import CombinatoryImageRules using (Tuple; []; _∷_; lookup; one; two)

-- Context indices are retained literally; rank/type payloads are explicit.
data Fibre : Set where
  contexts : Fibre
  types terms : D.Tree → Fibre
  substitutions : D.Tree → D.Tree → Fibre

Data : Fibre → Set
Data contexts = D.Tree
Data (types Γ) = Σ D.Tree (λ _ → D.Tree)
Data (terms Γ) = Σ D.Tree (λ _ → Σ D.Tree (λ _ → D.Tree))
Data (substitutions Γ Δ) = D.Tree

judgment : (F : Fibre) → Data F → D.Tree
judgment contexts Γ = D.tag 40 (D.field1 Γ)
judgment (types Γ) (r , A) = D.tag 41 (D.field3 Γ r A)
judgment (terms Γ) (t , r , A) = D.tag 42 (D.field4 Γ t r A)
judgment (substitutions Γ Δ) σ = D.tag 43 (D.field3 Γ Δ σ)

equation : (F : Fibre) → Data F → Data F → D.Tree
equation contexts Γ Δ = D.tag 44 (D.field2 Γ Δ)
equation (types Γ) (a , A) (b , B) = D.tag 45 (D.field3 Γ (D.field2 a A) (D.field2 b B))
equation (terms Γ) (t , a , A) (u , b , B) = D.tag 46 (D.field3 Γ (D.field3 t a A) (D.field3 u b B))
equation (substitutions Γ Δ) σ τ = D.tag 47 (D.field4 Γ Δ σ τ)

module With {l : Nat} (additional : Tuple R.Rule l) where
  rules : Fin (236 + l) → R.Rule
  rules = lookup (Extension.append Laws.schemas additional)
  Certificate : D.Tree → Set
  Certificate = R.Derivation rules
  old-law : (schema : R.Rule) (i : Fin 236) → Laws.rules i ≡ schema → Extension.Action rules schema
  old-law schema i p = Extension.invoke rules (Extension.include {k = 236} l i) schema
    (Extension.agrees Laws.schemas additional i ∙ p)
  point : (schema : R.Rule) (i : Fin 157) → Points.rules i ≡ schema → Extension.Action rules schema
  point schema i p = old-law schema (Extension.include 45 (Extension.include 34 i))
    (Extension.agrees Representation.schemas Laws.new-schemas (Extension.include 34 i)
     ∙ Extension.agrees Points.schemas Representation.new-schemas i ∙ p)

  Represented : Fibre → Set
  Represented F = Σ (Data F) (λ x → Certificate (judgment F x))
  Related : (F : Fibre) → Represented F → Represented F → Set
  Related F x y = Certificate (equation F (fst x) (fst y))
  Carrier : Fibre → Set
  Carrier F = Represented F Q./ Related F

  class : {F : Fibre} → Represented F → Carrier F
  class x = Q.[ x ]

  path : {F : Fibre} (x y : Represented F) → Related F x y → class {F} x ≡ class {F} y
  path = Q.eq/

  reflexive : (F : Fibre) (x : Data F) → Certificate (judgment F x) → Certificate (equation F x x)
  reflexive contexts Γ p = old-law Laws.context-reflexivity-schema Laws.context-reflexivity-index refl
    (lookup (Γ ∷ [])) (one p)
  reflexive (types Γ) (r , A) p = old-law Laws.type-reflexivity-schema Laws.type-reflexivity-index refl
    (lookup (Γ ∷ r ∷ A ∷ [])) (one p)
  reflexive (terms Γ) (t , r , A) p = old-law Laws.term-reflexivity-schema Laws.term-reflexivity-index refl
    (lookup (Γ ∷ t ∷ r ∷ A ∷ [])) (one p)
  reflexive (substitutions Γ Δ) σ p = old-law Laws.sub-reflexivity-schema Laws.sub-reflexivity-index refl
    (lookup (Γ ∷ Δ ∷ σ ∷ [])) (one p)

  -- Different derivation histories of the SAME full data are identified by
  -- an actual finite reflexivity certificate, not a proof-irrelevance axiom.
  history : (F : Fibre) (x : Data F) (p q : Certificate (judgment F x))
    → class {F} (x , p) ≡ class {F} (x , q)
  history F x p q = Q.eq/ (x , p) (x , q) (reflexive F x p)

  module Eliminate (F : Fibre) where
    -- Nondependent and dependent elimination have separate law obligations.
    rec : {X : Set} → isSet X → (f : Represented F → X)
      → ((x y : Represented F) → Related F x y → f x ≡ f y)
      → Carrier F → X
    rec = Q.rec

    rec-computes : {X : Set} (set : isSet X) (f : Represented F → X)
      (respect : (x y : Represented F) → Related F x y → f x ≡ f y) (x : Represented F)
      → rec set f respect Q.[ x ] ≡ f x
    rec-computes set f respect x = refl

    elim : {P : Carrier F → Set} → (∀ x → isSet (P x))
      → (f : (x : Represented F) → P Q.[ x ])
      → ((x y : Represented F) (e : Related F x y)
        → PathP (λ i → P (Q.eq/ x y e i)) (f x) (f y))
      → (x : Carrier F) → P x
    elim = Q.elim

    elim-computes : {P : Carrier F → Set} (set : ∀ x → isSet (P x))
      (f : (x : Represented F) → P Q.[ x ])
      (respect : (x y : Represented F) (e : Related F x y)
        → PathP (λ i → P (Q.eq/ x y e i)) (f x) (f y)) (x : Represented F)
      → elim set f respect Q.[ x ] ≡ f x
    elim-computes set f respect x = refl

    elim-equation : {P : Carrier F → Set} (set : ∀ x → isSet (P x))
      (f : (x : Represented F) → P Q.[ x ])
      (respect : (x y : Represented F) (e : Related F x y)
        → PathP (λ i → P (Q.eq/ x y e i)) (f x) (f y))
      (x y : Represented F) (e : Related F x y)
      → (λ i → elim set f respect (Q.eq/ x y e i)) ≡ respect x y e
    elim-equation set f respect x y e = refl

    unique-dependent : {P : Carrier F → Set} (set : ∀ x → isSet (P x))
      (f g : (x : Carrier F) → P x)
      → ((x : Represented F) → f Q.[ x ] ≡ g Q.[ x ]) → f ≡ g
    unique-dependent set f g at = funExt (Q.elimProp (λ x → set x (f x) (g x)) at)

    unique : {X : Set} (set : isSet X) (f g : Carrier F → X)
      → ((x : Represented F) → f Q.[ x ] ≡ g Q.[ x ]) → f ≡ g
    unique set f g at = funExt (Q.elimProp (λ x → set (f x) (g x)) at)

    -- Respect for equations entails independence of certificate history.
    respects-history : {X : Set} (f : Represented F → X)
      (respect : (x y : Represented F) → Related F x y → f x ≡ f y)
      (x : Data F) (p q : Certificate (judgment F x)) → f (x , p) ≡ f (x , q)
    respects-history f respect x p q = respect (x , p) (x , q) (reflexive F x p)

  -- The explicit context rules act on arbitrary certificates in the full
  -- table. They preserve the indexed DATA, while producing actual new guards.
  type-context : (Γ Δ : D.Tree) → Certificate (equation contexts Γ Δ)
    → Represented (types Γ) → Represented (types Δ)
  type-context Γ Δ e ((a , A) , p) = (a , A) ,
    point Points.type-context-schema Points.type-context-index refl
      (lookup (Γ ∷ Δ ∷ a ∷ A ∷ [])) (two e p)

  type-context-respects : (Γ Δ : D.Tree) (e : Certificate (equation contexts Γ Δ))
    (x y : Represented (types Γ)) → Related (types Γ) x y
    → Related (types Δ) (type-context Γ Δ e x) (type-context Γ Δ e y)
  type-context-respects Γ Δ e ((a , A) , p) ((b , B) , q) h =
    old-law Laws.type-equality-context-schema Laws.type-equality-context-index refl
      (lookup (Γ ∷ Δ ∷ a ∷ A ∷ b ∷ B ∷ [])) (two e h)

  transport-type : (Γ Δ : D.Tree) → Certificate (equation contexts Γ Δ)
    → Carrier (types Γ) → Carrier (types Δ)
  transport-type Γ Δ e = Q.rec Q.squash/ (λ x → class {types Δ} (type-context Γ Δ e x))
    (λ x y h → path {types Δ} (type-context Γ Δ e x) (type-context Γ Δ e y) (type-context-respects Γ Δ e x y h))
  transport-type-computes : (Γ Δ : D.Tree) (e : Certificate (equation contexts Γ Δ))
    (x : Represented (types Γ)) → transport-type Γ Δ e (class {types Γ} x) ≡ class {types Δ} (type-context Γ Δ e x)
  transport-type-computes Γ Δ e x = refl

  term-context : (Γ Δ : D.Tree) → Certificate (equation contexts Γ Δ)
    → Represented (terms Γ) → Represented (terms Δ)
  term-context Γ Δ e ((t , a , A) , p) = (t , a , A) ,
    point Points.term-context-schema Points.term-context-index refl
      (lookup (Γ ∷ Δ ∷ t ∷ a ∷ A ∷ [])) (two e p)

  term-context-respects : (Γ Δ : D.Tree) (e : Certificate (equation contexts Γ Δ))
    (x y : Represented (terms Γ)) → Related (terms Γ) x y
    → Related (terms Δ) (term-context Γ Δ e x) (term-context Γ Δ e y)
  term-context-respects Γ Δ e ((t , a , A) , p) ((u , b , B) , q) h =
    old-law Laws.term-equality-context-schema Laws.term-equality-context-index refl
      (lookup (Γ ∷ Δ ∷ t ∷ a ∷ A ∷ u ∷ b ∷ B ∷ [])) (two e h)

  transport-term : (Γ Δ : D.Tree) → Certificate (equation contexts Γ Δ)
    → Carrier (terms Γ) → Carrier (terms Δ)
  transport-term Γ Δ e = Q.rec Q.squash/ (λ x → class {terms Δ} (term-context Γ Δ e x))
    (λ x y h → path {terms Δ} (term-context Γ Δ e x) (term-context Γ Δ e y) (term-context-respects Γ Δ e x y h))
  transport-term-computes : (Γ Δ : D.Tree) (e : Certificate (equation contexts Γ Δ))
    (x : Represented (terms Γ)) → transport-term Γ Δ e (class {terms Γ} x) ≡ class {terms Δ} (term-context Γ Δ e x)
  transport-term-computes Γ Δ e x = refl

  sub-context : (Γ Δ Θ Ξ : D.Tree)
    → Certificate (equation contexts Γ Δ) → Certificate (equation contexts Θ Ξ)
    → Represented (substitutions Γ Θ) → Represented (substitutions Δ Ξ)
  sub-context Γ Δ Θ Ξ e f (σ , p) = σ ,
    point Points.sub-context-schema Points.sub-context-index refl
      (lookup (Γ ∷ Δ ∷ Θ ∷ Ξ ∷ σ ∷ []))
      (three e f p)
    where
    open import CombinatoryReadbackRules using (three)

  sub-context-respects : (Γ Δ Θ Ξ : D.Tree)
    (e : Certificate (equation contexts Γ Δ)) (f : Certificate (equation contexts Θ Ξ))
    (x y : Represented (substitutions Γ Θ)) → Related (substitutions Γ Θ) x y
    → Related (substitutions Δ Ξ) (sub-context Γ Δ Θ Ξ e f x) (sub-context Γ Δ Θ Ξ e f y)
  sub-context-respects Γ Δ Θ Ξ e f (σ , p) (τ , q) h =
    old-law Laws.sub-equality-context-schema Laws.sub-equality-context-index refl
      (lookup (Γ ∷ Δ ∷ Θ ∷ Ξ ∷ σ ∷ τ ∷ [])) (three e f h)
    where
    open import CombinatoryReadbackRules using (three)

  transport-sub : (Γ Δ Θ Ξ : D.Tree)
    → Certificate (equation contexts Γ Δ) → Certificate (equation contexts Θ Ξ)
    → Carrier (substitutions Γ Θ) → Carrier (substitutions Δ Ξ)
  transport-sub Γ Δ Θ Ξ e f = Q.rec Q.squash/ (λ x → class {substitutions Δ Ξ} (sub-context Γ Δ Θ Ξ e f x))
    (λ x y h → path {substitutions Δ Ξ} (sub-context Γ Δ Θ Ξ e f x) (sub-context Γ Δ Θ Ξ e f y) (sub-context-respects Γ Δ Θ Ξ e f x y h))
  transport-sub-computes : (Γ Δ Θ Ξ : D.Tree)
    (e : Certificate (equation contexts Γ Δ)) (f : Certificate (equation contexts Θ Ξ))
    (x : Represented (substitutions Γ Θ))
    → transport-sub Γ Δ Θ Ξ e f (class {substitutions Γ Θ} x) ≡ class {substitutions Δ Ξ} (sub-context Γ Δ Θ Ξ e f x)
  transport-sub-computes Γ Δ Θ Ξ e f x = refl

  -- Context reindexing is independent of which context-equation certificate
  -- was used. The proof is history identification in the target fibre.
  transport-type-independent : (Γ Δ : D.Tree)
    (e f : Certificate (equation contexts Γ Δ)) → transport-type Γ Δ e ≡ transport-type Γ Δ f
  transport-type-independent Γ Δ e f = Eliminate.unique (types Γ) Q.squash/
    (transport-type Γ Δ e) (transport-type Γ Δ f)
    (λ { ((a , A) , p) → history (types Δ) (a , A)
      (snd (type-context Γ Δ e ((a , A) , p))) (snd (type-context Γ Δ f ((a , A) , p))) })

  transport-term-independent : (Γ Δ : D.Tree)
    (e f : Certificate (equation contexts Γ Δ)) → transport-term Γ Δ e ≡ transport-term Γ Δ f
  transport-term-independent Γ Δ e f = Eliminate.unique (terms Γ) Q.squash/
    (transport-term Γ Δ e) (transport-term Γ Δ f)
    (λ { ((t , a , A) , p) → history (terms Δ) (t , a , A)
      (snd (term-context Γ Δ e ((t , a , A) , p))) (snd (term-context Γ Δ f ((t , a , A) , p))) })

  transport-sub-independent : (Γ Δ Θ Ξ : D.Tree)
    (e e′ : Certificate (equation contexts Γ Δ)) (f f′ : Certificate (equation contexts Θ Ξ))
    → transport-sub Γ Δ Θ Ξ e f ≡ transport-sub Γ Δ Θ Ξ e′ f′
  transport-sub-independent Γ Δ Θ Ξ e e′ f f′ = Eliminate.unique (substitutions Γ Θ) Q.squash/
    (transport-sub Γ Δ Θ Ξ e f) (transport-sub Γ Δ Θ Ξ e′ f′)
    (λ { (σ , p) → history (substitutions Δ Ξ) σ
      (snd (sub-context Γ Δ Θ Ξ e f (σ , p))) (snd (sub-context Γ Δ Θ Ξ e′ f′ (σ , p))) })

  transport-type-identity : (Γ : D.Tree) (e : Certificate (equation contexts Γ Γ))
    → transport-type Γ Γ e ≡ (λ x → x)
  transport-type-identity Γ e = Eliminate.unique (types Γ) Q.squash/
    (transport-type Γ Γ e) (λ x → x)
    (λ { ((a , A) , p) → history (types Γ) (a , A) (snd (type-context Γ Γ e ((a , A) , p))) p })

  transport-type-composition : (Γ Δ Θ : D.Tree)
    (e : Certificate (equation contexts Γ Δ)) (f : Certificate (equation contexts Δ Θ))
    (g : Certificate (equation contexts Γ Θ))
    → (λ x → transport-type Δ Θ f (transport-type Γ Δ e x)) ≡ transport-type Γ Θ g
  transport-type-composition Γ Δ Θ e f g = Eliminate.unique (types Γ) Q.squash/ _ _
    (λ { ((a , A) , p) → history (types Θ) (a , A)
      (snd (type-context Δ Θ f (type-context Γ Δ e ((a , A) , p))))
      (snd (type-context Γ Θ g ((a , A) , p))) })

  transport-term-identity : (Γ : D.Tree) (e : Certificate (equation contexts Γ Γ))
    → transport-term Γ Γ e ≡ (λ x → x)
  transport-term-identity Γ e = Eliminate.unique (terms Γ) Q.squash/
    (transport-term Γ Γ e) (λ x → x)
    (λ { ((t , a , A) , p) → history (terms Γ) (t , a , A) (snd (term-context Γ Γ e ((t , a , A) , p))) p })

  transport-term-composition : (Γ Δ Θ : D.Tree)
    (e : Certificate (equation contexts Γ Δ)) (f : Certificate (equation contexts Δ Θ))
    (g : Certificate (equation contexts Γ Θ))
    → (λ x → transport-term Δ Θ f (transport-term Γ Δ e x)) ≡ transport-term Γ Θ g
  transport-term-composition Γ Δ Θ e f g = Eliminate.unique (terms Γ) Q.squash/ _ _
    (λ { ((t , a , A) , p) → history (terms Θ) (t , a , A)
      (snd (term-context Δ Θ f (term-context Γ Δ e ((t , a , A) , p))))
      (snd (term-context Γ Θ g ((t , a , A) , p))) })

  transport-sub-identity : (Γ Δ : D.Tree)
    (e : Certificate (equation contexts Γ Γ)) (f : Certificate (equation contexts Δ Δ))
    → transport-sub Γ Γ Δ Δ e f ≡ (λ x → x)
  transport-sub-identity Γ Δ e f = Eliminate.unique (substitutions Γ Δ) Q.squash/
    (transport-sub Γ Γ Δ Δ e f) (λ x → x)
    (λ { (σ , p) → history (substitutions Γ Δ) σ (snd (sub-context Γ Γ Δ Δ e f (σ , p))) p })

  transport-sub-composition : (Γ Δ Θ Ξ Φ Ψ : D.Tree)
    (e : Certificate (equation contexts Γ Δ)) (f : Certificate (equation contexts Δ Θ))
    (g : Certificate (equation contexts Γ Θ))
    (h : Certificate (equation contexts Ξ Φ)) (i : Certificate (equation contexts Φ Ψ))
    (j : Certificate (equation contexts Ξ Ψ))
    → (λ x → transport-sub Δ Θ Φ Ψ f i (transport-sub Γ Δ Ξ Φ e h x))
      ≡ transport-sub Γ Θ Ξ Ψ g j
  transport-sub-composition Γ Δ Θ Ξ Φ Ψ e f g h i j =
    Eliminate.unique (substitutions Γ Ξ) Q.squash/ _ _
      (λ { (σ , p) → history (substitutions Θ Ψ) σ
        (snd (sub-context Δ Θ Φ Ψ f i (sub-context Γ Δ Ξ Φ e h (σ , p))))
        (snd (sub-context Γ Θ Ξ Ψ g j (σ , p))) })
