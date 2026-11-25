{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedDisplayedContexts where

-- Context equality includes the actual dependent environment. This is
-- alignment over Strong's existing context carrier, not a fresh quotient.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (J; substRefl)
import StrongCombinatory as C
import CombinatoryOriginalGraph as G
import CombinatoryOriginalConstructors as Form
import CombinatoryOriginalAlignment as Alignment
import CombinatoryOriginalOperationReadout as Operations
import CombinatoryRealizationRawSoundness as Sound
import CombinatoryDelayedDisplayedQuotation as Display
import CombinatoryDelayedDirectCertificates as Direct
import CombinatoryDelayedSyntax as D
import CombinatoryRankedExpansionContexts as Ranked
import CombinatoryRankedExpansionContextLaws as View
import CombinatoryQuotientTypeCodes as Codes
import CombinatoryExpansionTyping as E
import CombinatoryExpansionTypingNative as Native
private variable n : Nat

Package : Nat → Set
Package n = Σ C.Con (G.Environment n)

TypeAt : Package n → E.Shape n → Nat → Set
TypeAt P A r = Form.Form (snd P) A r

extend : (P : Package n) {r : Nat} → C.Ty (fst P) r → Package (suc n)
extend P A = C.ext (fst P) A , C.extendEnv (snd P) A

extend-along : {P Q : Package n} (p : P ≡ Q) {r : Nat} {A : E.Shape n}
  (D : TypeAt P A r)
  → extend P (Form.Form.type D)
      ≡ extend Q (Form.Form.type (subst (λ P → TypeAt P A r) p D))
extend-along {P = P} p {r} {A} D = J
  (λ Q p → extend P (Form.Form.type D)
    ≡ extend Q (Form.Form.type (subst (λ P → TypeAt P A r) p D)))
  (cong (λ F → extend P (Form.Form.type F)) (sym (substRefl {B = λ P → TypeAt P A r} D))) p

View : {n : Nat} (Ξ : Ranked.Context n) (P : Package n) → Set
View {zero} Ξ P = P ≡ (C.empty , C.emptyEnv)
View {suc n} Ξ P = Σ (Package n) (λ Q →
  Σ (Display.ContextGraph (View.parent Ξ) (fst Q) (snd Q)) (λ _ →
  Σ (C.Ty (fst Q) (View.rank Ξ)) (λ A →
  Σ (G.Graph (snd Q) (View.code Ξ) (Codes.code A)) (λ _ → P ≡ extend Q A))))

view : ∀ {n Γ} {Ξ : Ranked.Context n} {ν : G.Environment n Γ}
  → Display.ContextGraph Ξ Γ ν → View Ξ (Γ , ν)
view Display.empty = refl
view (Display.extend {Γ = Γ} {ν = ν} c A g) = (Γ , ν) , c , A , g , refl

extend-ranked : (P : Package n) → C.RankedTy (fst P) → Package (suc n)
extend-ranked P A = extend P (snd A)

module Interpret (operations : Operations.Operations) (readout : Sound.Readout)
  (scoped : Operations.Scoped operations readout) where
  private module Meaning = Display.Interpret operations readout scoped

  related : {Ξ Ζ : Ranked.Context n} {Γ Δ : C.Con}
    {ν : G.Environment n Γ} {μ : G.Environment n Δ}
    → View.Related Ξ Ζ → Display.ContextGraph Ξ Γ ν → Display.ContextGraph Ζ Δ μ
    → _≡_ {A = Package n} (Γ , ν) (Δ , μ)
  related {zero} e left right = view left ∙ sym (view right)
  related {suc n} {Ξ} {Ζ} e left right =
    let lv = view left
        rv = view right
        lp = fst lv
        rp = fst rv
        lc = fst (snd lv)
        rc = fst (snd rv)
        D = fst (snd (snd lv))
        E = fst (snd (snd rv))
        d = fst (snd (snd (snd lv)))
        e′ = fst (snd (snd (snd rv)))
        previous = related (fst (snd e)) lc rc
        transported = subst (λ P → TypeAt P (View.code Ξ) (View.rank Ξ)) previous (Form.form D d)
        same = Meaning.Quote.compare-types (snd rp)
          (View.rank Ξ , Form.Form.type transported) (View.rank Ζ , E)
          (Form.Form.graph transported) e′ (Native.sound-equality (snd (snd (snd (snd e)))))
    in snd (snd (snd (snd lv))) ∙ extend-along previous (Form.form D d)
      ∙ cong (extend-ranked rp) same ∙ sym (snd (snd (snd (snd rv))))

  ranked : {Ξ Ζ : Ranked.Context n} {Γ Δ : C.Con}
    {ν : G.Environment n Γ} {μ : G.Environment n Δ}
    → Ranked.Equal Ξ Ζ → Display.ContextGraph Ξ Γ ν → Display.ContextGraph Ζ Δ μ
    → _≡_ {A = Package n} (Γ , ν) (Δ , μ)
  ranked e = related (View.related e)

  context : {Γ Δ : D.Context n} (Ω : Display.Context Γ) (Ψ : Display.Context Δ)
    → Direct.ContextEq Γ Δ
    → _≡_ {A = Package n} (Display.Context.world Ω , Display.Context.environment Ω)
        (Display.Context.world Ψ , Display.Context.environment Ψ)
  context Ω Ψ e = ranked e (Display.Context.graph Ω) (Display.Context.graph Ψ)
