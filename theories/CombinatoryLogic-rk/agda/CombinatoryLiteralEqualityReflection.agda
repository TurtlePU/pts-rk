{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryLiteralEqualityReflection where

-- Every existing runtime derivation is a derivation in the pure signature.
-- This direction is needed when consuming the checked normalizer's equation.
open import PTSPrelude
open import FiniteSyntax using (Fin; fsuc)
import CatalogueStages as St
import CombinatoryLiteralPatterns as P
import CombinatoryLiteralEquality as E
import CombinatoryLiteralPatternInterpretation as Embed
import CombinatoryAnnotatedCode as A
import CombinatoryCanonicalCatalogue as Catalogue
import CombinatoryRawBracket as Raw
import DependentBracketImages as I
import DependentCombinatoryMachine as M
import DependentStrongEquality as Base
import CombinatorySourceEquality as Runtime
private module T = A.Syntax A.CatalogueAtom
private variable m n : Nat

decode : I.Code n → P.Code n
decode (I.atom (M.universe i)) = P.universe i
decode (I.atom (M.k a b)) = P.atom (A.base (A.K a b))
decode (I.atom (M.p a b)) = P.atom (A.base (A.P a b))
decode (I.atom (M.s a b c)) = P.atom (A.base (A.S a b c))
decode (I.identity-atom a) = P.atom (A.I1 a)
decode (I.i6 a b) = P.atom (A.I6 a b)
decode (I.i7 a b) = P.atom (A.I7 a b)
decode (I.p3 a b c) = P.atom (A.P3 a b c)
decode (I.classifier-atom h) = P.atom (A.classifier h)
decode (I.stage-atom s) = P.atom (A.stage s)
decode (I.var i) = P.var i
decode (I._·_ f x) = P._·_ (decode f) (decode x)

atom : (h : A.CatalogueAtom) → decode (Raw.atom-code {n} h) ≡ P.atom h
atom (A.base (A.K a b)) = refl
atom (A.base (A.P a b)) = refl
atom (A.base (A.S a b c)) = refl
atom (A.classifier h) = refl
atom (A.stage s) = refl
atom (A.I1 a) = refl
atom (A.I6 a b) = refl
atom (A.I7 a b) = refl
atom (A.P3 a b c) = refl

retract : (t : P.Code n) → decode (Embed.code t) ≡ t
retract (P.universe i) = refl
retract (P.atom h) = atom h
retract (P.var i) = refl
retract (P._·_ f x) = cong₂ P._·_ (retract f) (retract x)

rename : (ρ : Fin m → Fin n) (t : I.Code m) → decode (I.rename ρ t) ≡ P.rename ρ (decode t)
rename ρ (I.atom (M.universe i)) = refl
rename ρ (I.atom (M.k a b)) = refl
rename ρ (I.atom (M.p a b)) = refl
rename ρ (I.atom (M.s a b c)) = refl
rename ρ (I.identity-atom a) = refl
rename ρ (I.i6 a b) = refl
rename ρ (I.i7 a b) = refl
rename ρ (I.p3 a b c) = refl
rename ρ (I.classifier-atom h) = refl
rename ρ (I.stage-atom s) = refl
rename ρ (I.var i) = refl
rename ρ (I._·_ f x) = cong₂ P._·_ (rename ρ f) (rename ρ x)

replace : (σ : Fin m → I.Code n) (t : I.Code m)
  → decode (I.replace σ t) ≡ E.replace (λ i → decode (σ i)) (decode t)
replace σ (I.atom (M.universe i)) = refl
replace σ (I.atom (M.k a b)) = refl
replace σ (I.atom (M.p a b)) = refl
replace σ (I.atom (M.s a b c)) = refl
replace σ (I.identity-atom a) = refl
replace σ (I.i6 a b) = refl
replace σ (I.i7 a b) = refl
replace σ (I.p3 a b c) = refl
replace σ (I.classifier-atom h) = refl
replace σ (I.stage-atom s) = refl
replace σ (I.var i) = refl
replace σ (I._·_ f x) = cong₂ P._·_ (replace σ f) (replace σ x)

erase : (t : T.Code n) → decode (Raw.erase t) ≡ P.erase t
erase (T.universe i) = refl
erase (T.atom h) = atom h
erase (T.var i) = refl
erase (T.application a b D E f x) = cong₂ P._·_ (erase f) (erase x)

image : {D f : I.Code n} {b : I.Code (suc n)} → I.Image D f b → P.Image (decode D) (decode f) (decode b)
image (I.identity a) = P.identity a
image {D = D} (I.constant r a T t) = subst
  (P.Image (decode D) (P.atom (A.base (A.K r a)) P.· decode T P.· decode D P.· decode t))
  (sym (rename fsuc t)) (P.constant r a (decode T) (decode t))
image (I.application a b c B C p q) = P.application a b c (decode B) (decode C) (image p) (image q)

single : (x : I.Code n) (i : Fin (suc n)) → decode (I.single x i) ≡ E.single (decode x) i
single x i = St.fin-cases (λ i → decode (I.single x i) ≡ E.single (decode x) i) i refl (λ j → refl)

apply-image : {D f : I.Code n} {b : I.Code (suc n)} (p : I.Image D f b) (x : I.Code n)
  → decode (I.apply-image p x) ≡ E.replace (E.single (decode x)) (decode b)
apply-image p x = replace (I.single x) (I.open-image p)
  ∙ cong (λ σ → E.replace σ (decode (I.open-image p))) (funExt (single x))
  ∙ cong (λ t → E.replace (E.single (decode x)) (decode t)) (I.open-exact p)

cast : ∀ {t u t′ u′ : P.Code n} → t ≡ t′ → u ≡ u′ → E._≈_ t u → E._≈_ t′ u′
cast p q e = subst (λ X → E._≈_ (fst X) (snd X)) (λ i → p i , q i) e

basic : {t u : I.Code n} → Base._≈_ t u → E._≈_ (decode t) (decode u)
basic Base.eq-refl = E.refl≈
basic (Base.eq-sym p) = E.sym≈ (basic p)
basic (Base.eq-trans p q) = E.trans≈ (basic p) (basic q)
basic (Base.eq-app p q) = E.application (basic p) (basic q)
basic (Base.beta-I a D x) = E.beta-I a (decode D) (decode x)
basic (Base.beta-K a b D E x y) = E.beta-K a b (decode D) (decode E) (decode x) (decode y)
basic (Base.beta-S a b c D E F f g x) = E.beta-S a b c (decode D) (decode E) (decode F) (decode f) (decode g) (decode x)
basic (Base.beta-I7 a b D x) = E.beta-I7 a b (decode D) (decode x)
basic (Base.xi-image p q d b) = E.image (image p) (image q) (basic d) (basic b)
basic (Base.pi-image a r a′ r′ p q d b) = E.product a r a′ r′ (image p) (image q) (basic d) (basic b)
basic (Base.beta-image p x) = cast refl (sym (apply-image p x)) (E.beta-image (image p) (decode x))
basic (Base.eq-replace {t = t} {u} σ τ p es) = cast (sym (replace σ t)) (sym (replace τ u))
  (E.substitution (λ i → decode (σ i)) (λ i → decode (τ i)) (basic p) (λ i → basic (es i)))

interpret : {t u : I.Code n} → Runtime._≈_ t u → E._≈_ (decode t) (decode u)
interpret (Runtime.basic p) = basic p
interpret Runtime.refl≈ = E.refl≈
interpret (Runtime.sym≈ p) = E.sym≈ (interpret p)
interpret (Runtime.trans≈ p q) = E.trans≈ (interpret p) (interpret q)
interpret (Runtime.application p q) = E.application (interpret p) (interpret q)
interpret (Runtime.image p q d b) = E.image (image p) (image q) (interpret d) (interpret b)
interpret (Runtime.product a r a′ r′ p q d b) = E.product a r a′ r′ (image p) (image q) (interpret d) (interpret b)
interpret (Runtime.reconstruction h) = cast (sym (atom h))
  (sym (rename (λ ()) (Raw.erase (Catalogue.canonical h)) ∙ cong (P.rename (λ ())) (erase (Catalogue.canonical h))))
  (E.reconstruction h)
interpret (Runtime.substitution {t = t} {u} σ τ p es) = cast (sym (replace σ t)) (sym (replace τ u))
  (E.substitution (λ i → decode (σ i)) (λ i → decode (τ i)) (interpret p) (λ i → interpret (es i)))

reflect : {t u : P.Code n} → Runtime._≈_ (Embed.code t) (Embed.code u) → E._≈_ t u
reflect {t = t} {u} p = cast (retract t) (retract u) (interpret p)

annotated : {t u : T.Code n} → Runtime._≈_ (Raw.erase t) (Raw.erase u) → E._≈_ (P.erase t) (P.erase u)
annotated {t = t} {u} p = cast (erase t) (erase u) (interpret p)
