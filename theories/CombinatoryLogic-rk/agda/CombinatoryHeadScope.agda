{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryHeadScope where

-- Scope-free telescope data avoids dependent matching of two rank lists.
-- Every fixed head has the same serialized shape in any ambient scope.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import CatalogueStages as St
import CatalogueBasis as B
import CombinatoryAnnotatedCode as A
import CombinatoryLiteralReadback as L
import CombinatoryLiteralHeads as H
import CombinatoryDataTree as D
private variable n m k r : Nat

data Telescope : Set where
  end : D.Tree → Telescope
  bind : D.Tree → Telescope → Telescope

forget : {rs : St.Ranks k} → H.Telescope n rs r → Telescope
forget (H.end T) = end (L.shape T)
forget (H.bind A ts) = bind (L.shape A) (forget ts)
term : Telescope → D.Tree
term (end t) = t
term (bind A ts) = D.tag 5 (D.field2 A (term ts))
cut : Telescope → Nat → Nat → Telescope
cut ts zero d = end (D.tag 0 (D.field1 (D.number d)))
cut (end t) (suc j) d = end (D.tag 0 (D.field1 (D.number d)))
cut (bind A ts) (suc j) d = bind A (cut ts j d)
domain : Telescope → Nat → Telescope
domain (end t) j = end t
domain (bind A ts) zero = end A
domain (bind A ts) (suc j) = bind A (domain ts j)
exposed : Telescope → Nat → D.Tree
exposed (end t) j = t
exposed (bind A ts) zero = D.tag 5 (D.field2 A (term ts))
exposed (bind A ts) (suc j) = D.tag 4 (D.field2 A (exposed ts j))

term-agrees : {rs : St.Ranks k} (ts : H.Telescope n rs r) → L.shape (H.term ts) ≡ term (forget ts)
term-agrees (H.end t) = refl
term-agrees (H.bind A ts) = cong (λ b → D.tag 5 (D.field2 (L.shape A) b)) (term-agrees ts)
cut-agrees : {rs : St.Ranks k} (ts : H.Telescope n rs r) (j : Fin (suc k)) (d : Nat)
  → forget (H.cut ts j d) ≡ cut (forget ts) (St.index j) d
cut-agrees {r = r} (H.end t) j d = St.fin-cases
  (λ j → forget (H.cut (H.end {r = r} t) j d) ≡ cut (forget (H.end {r = r} t)) (St.index j) d)
  j refl (λ ())
cut-agrees {rs = a St.∷ rs} (H.bind A ts) j d = St.fin-cases
  (λ j → forget (H.cut (H.bind {a = a} A ts) j d) ≡ cut (forget (H.bind {a = a} A ts)) (St.index j) d)
  j refl (λ v → cong (bind (L.shape A)) (cut-agrees ts v d))
domain-agrees : {rs : St.Ranks k} (ts : H.Telescope n rs r) (j : Fin k)
  → forget (H.domain-telescope ts j) ≡ domain (forget ts) (St.index j)
domain-agrees (H.end t) ()
domain-agrees {rs = a St.∷ rs} (H.bind A ts) j = St.fin-cases
  (λ j → forget (H.domain-telescope (H.bind {a = a} A ts) j) ≡ domain (forget (H.bind {a = a} A ts)) (St.index j))
  j refl (λ v → cong (bind (L.shape A)) (domain-agrees ts v))
exposed-agrees : {rs : St.Ranks k} (ts : H.Telescope n rs r) (j : Fin (suc k))
  → L.shape (H.exposed ts j) ≡ exposed (forget ts) (St.index j)
exposed-agrees (H.end t) j = refl
exposed-agrees {rs = a St.∷ rs} (H.bind A ts) j = St.fin-cases
  (λ j → L.shape (H.exposed (H.bind {a = a} A ts) j) ≡ exposed (forget (H.bind {a = a} A ts)) (St.index j)) j
  (cong (λ b → D.tag 5 (D.field2 (L.shape A) b)) (term-agrees ts))
  (λ v → cong (λ b → D.tag 4 (D.field2 (L.shape A) b)) (exposed-agrees ts v))

fixed : (h : B.Atom) → forget (H.fixed {n} h) ≡ forget (H.fixed {m} h)
fixed (B.K a b) = refl
fixed (B.P a b) = refl
fixed (B.S a b c) = refl
fixed (B.I1 a) = refl
fixed (B.I6 a b) = refl
fixed (B.I7 a b) = refl
fixed (B.P3 a b c) = refl

subject : (s : St.Scheme) → L.shape (H.subject {n} s) ≡ L.shape (H.subject {m} s)
subject (St.full h e) = exposed-agrees (H.fixed h) e
  ∙ cong (λ ts → exposed ts (St.index e)) (fixed h) ∙ sym (exposed-agrees (H.fixed h) e)
subject (St.sort-tail h j e d) = exposed-agrees (H.cut (H.fixed h) j d) e
  ∙ cong (λ ts → exposed ts (St.index e))
    (cut-agrees (H.fixed h) j d ∙ cong (λ ts → cut ts (St.index j) d) (fixed h) ∙ sym (cut-agrees (H.fixed h) j d))
  ∙ sym (exposed-agrees (H.cut (H.fixed h) j d) e)
subject (St.domain-prefix h j e) = exposed-agrees (H.domain-telescope (H.fixed h) j) e
  ∙ cong (λ ts → exposed ts (St.index e))
    (domain-agrees (H.fixed h) j ∙ cong (λ ts → domain ts (St.index j)) (fixed h) ∙ sym (domain-agrees (H.fixed h) j))
  ∙ sym (exposed-agrees (H.domain-telescope (H.fixed h) j) e)

head : (h : A.CatalogueAtom) → L.shape (H.head {n} h) ≡ L.shape (H.head {m} h)
head (A.base (A.K a b)) = refl
head (A.base (A.P a b)) = refl
head (A.base (A.S a b c)) = refl
head (A.I1 a) = refl
head (A.I6 a b) = refl
head (A.I7 a b) = refl
head (A.P3 a b c) = refl
head (A.classifier h) = term-agrees (H.fixed h) ∙ cong term (fixed h) ∙ sym (term-agrees (H.fixed h))
head (A.stage s) = subject s
