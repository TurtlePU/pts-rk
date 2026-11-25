{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryLiteralEqualityInterpretation where

-- Proof bridge only: the pure source relation is exactly the fixed runtime
-- relation already justified by original annotated beta.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import CatalogueStages as St
import CombinatoryLiteralPatterns as P
import CombinatoryLiteralEquality as E
import CombinatoryLiteralPatternInterpretation as Embed
import CombinatoryAnnotatedCode as A
import CombinatoryRawBracket as Raw
import CombinatoryCanonicalCatalogue as Catalogue
import DependentBracketImages as I
import DependentStrongEquality as Base
import CombinatorySourceEquality as Runtime
import CombinatorySourceEqualitySound as RuntimeSound
import NativeTyping as Native
private variable m n : Nat

private
  atom-replace : (σ : Fin m → I.Code n) (h : A.CatalogueAtom)
    → I.replace σ (Raw.atom-code h) ≡ Raw.atom-code h
  atom-replace σ (A.base (A.K a b)) = refl
  atom-replace σ (A.base (A.P a b)) = refl
  atom-replace σ (A.base (A.S a b c)) = refl
  atom-replace σ (A.classifier h) = refl
  atom-replace σ (A.stage s) = refl
  atom-replace σ (A.I1 a) = refl
  atom-replace σ (A.I6 a b) = refl
  atom-replace σ (A.I7 a b) = refl
  atom-replace σ (A.P3 a b c) = refl

replace : (σ : Fin m → P.Code n) (t : P.Code m)
  → Embed.code (E.replace σ t) ≡ I.replace (λ i → Embed.code (σ i)) (Embed.code t)
replace σ (P.universe i) = refl
replace σ (P.atom h) = sym (atom-replace (λ i → Embed.code (σ i)) h)
replace σ (P.var i) = refl
replace σ (P._·_ f x) = cong₂ I._·_ (replace σ f) (replace σ x)

single : (x : P.Code n) (i : Fin (suc n)) → Embed.code (E.single x i) ≡ I.single (Embed.code x) i
single x i = St.fin-cases (λ i → Embed.code (E.single x i) ≡ I.single (Embed.code x) i) i refl (λ j → refl)

substitute : (b : P.Code (suc n)) (x : P.Code n)
  → Embed.code (E.replace (E.single x) b) ≡ I.replace (I.single (Embed.code x)) (Embed.code b)
substitute b x = replace (E.single x) b ∙ cong (λ σ → I.replace σ (Embed.code b)) (funExt (single x))

cast : ∀ {t u t′ u′ : I.Code n} → t ≡ t′ → u ≡ u′ → Runtime._≈_ t u → Runtime._≈_ t′ u′
cast p q e = subst (λ X → Runtime._≈_ (fst X) (snd X)) (λ i → p i , q i) e

interpret : {t u : P.Code n} → E._≈_ t u → Runtime._≈_ (Embed.code t) (Embed.code u)
interpret E.refl≈ = Runtime.refl≈
interpret (E.sym≈ p) = Runtime.sym≈ (interpret p)
interpret (E.trans≈ p q) = Runtime.trans≈ (interpret p) (interpret q)
interpret (E.application p q) = Runtime.application (interpret p) (interpret q)
interpret (E.beta-I a D x) = Runtime.basic (Base.beta-I a (Embed.code D) (Embed.code x))
interpret (E.beta-K a b D E x y) = Runtime.basic (Base.beta-K a b (Embed.code D) (Embed.code E) (Embed.code x) (Embed.code y))
interpret (E.beta-S a b c D E F f g x) = Runtime.basic (Base.beta-S a b c
  (Embed.code D) (Embed.code E) (Embed.code F) (Embed.code f) (Embed.code g) (Embed.code x))
interpret (E.beta-I7 a b D x) = Runtime.basic (Base.beta-I7 a b (Embed.code D) (Embed.code x))
interpret (E.image p q d b) = Runtime.image (Embed.image p) (Embed.image q) (interpret d) (interpret b)
interpret (E.product a r a′ r′ p q d b) = Runtime.product a r a′ r′ (Embed.image p) (Embed.image q) (interpret d) (interpret b)
interpret (E.beta-image {b = b} p x) = cast refl
  (cong (I.replace (I.single (Embed.code x))) (I.open-exact (Embed.image p)) ∙ sym (substitute b x))
  (Runtime.basic (Base.beta-image (Embed.image p) (Embed.code x)))
interpret (E.reconstruction h) = cast refl
  (sym (Embed.rename (λ ()) (P.erase (Catalogue.canonical h))
    ∙ cong (I.rename (λ ())) (Embed.erase (Catalogue.canonical h)))) (Runtime.reconstruction h)
interpret (E.substitution {t = t} {u} σ τ e es) = cast (sym (replace σ t)) (sym (replace τ u))
  (Runtime.substitution (λ i → Embed.code (σ i)) (λ i → Embed.code (τ i)) (interpret e) (λ i → interpret (es i)))

sound : {t u : P.Code n} → E._≈_ t u → Native.Beta (I.expand (Embed.code t)) (I.expand (Embed.code u))
sound p = RuntimeSound.sound (interpret p)
