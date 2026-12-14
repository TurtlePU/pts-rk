{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCodeSerialization where

-- A concrete finite-alphabet prefix word. Constructor tags fix field counts;
-- each natural/index is unary, terminated by stop. Difference lists avoid
-- traversing earlier fields when appending the recursively encoded children.
open import PTSPrelude
open import Cubical.Data.Nat using (_+_)
open import Cubical.Data.Nat.Properties using (+-assoc; +-zero)
open import Cubical.Data.List using (List; []; _∷_; length)
import CatalogueBasis as B
import CatalogueStages as S
import CombinatoryAnnotatedCode as A
import CombinatoryCodePayload as P
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

data Symbol : Set where
  tick stop : Symbol
  tag-k tag-p tag-s tag-i1 tag-i6 tag-i7 tag-p3 : Symbol
  tag-full tag-tail tag-domain : Symbol
  tag-base tag-classifier tag-stage : Symbol
  tag-universe tag-atom tag-slot tag-application : Symbol

-- The length certificate belongs to the serializer, not its input grammar.
record Block : Set where
  constructor block
  field
    put : List Symbol → List Symbol
    count : Nat
    sized : ∀ xs → length (put xs) ≡ count + length xs
open Block

symbol : Symbol → Block
symbol x = block (x ∷_) 1 (λ _ → refl)

number : Nat → Block
number zero = symbol stop
number (suc n) = block (λ xs → tick ∷ put (number n) xs)
  (suc (count (number n))) (λ xs → cong suc (sized (number n) xs))

number-count : (n : Nat) → count (number n) ≡ suc n
number-count zero = refl
number-count (suc n) = cong suc (number-count n)

_<>_ : Block → Block → Block
u <> v = block (λ xs → put u (put v xs)) (count u + count v)
  (λ xs → sized u (put v xs) ∙ cong (count u +_) (sized v xs)
    ∙ +-assoc (count u) (count v) (length xs))
infixr 20 _<>_

basis : B.Atom → Block
basis (B.K a b) = symbol tag-k <> number a <> number b
basis (B.P a b) = symbol tag-p <> number a <> number b
basis (B.S a b c) = symbol tag-s <> number a <> number b <> number c
basis (B.I1 a) = symbol tag-i1 <> number a
basis (B.I6 a b) = symbol tag-i6 <> number a <> number b
basis (B.I7 a b) = symbol tag-i7 <> number a <> number b
basis (B.P3 a b c) = symbol tag-p3 <> number a <> number b <> number c

scheme : S.Scheme → Block
scheme (S.full h e) = symbol tag-full <> basis h <> number (S.index e)
scheme (S.sort-tail h k e d) = symbol tag-tail <> basis h <> number (S.index k) <> number (S.index e) <> number d
scheme (S.domain-prefix h j e) = symbol tag-domain <> basis h <> number (S.index j) <> number (S.index e)

label : A.CatalogueAtom → Block
label (A.base (A.K a b)) = symbol tag-base <> basis (B.K a b)
label (A.base (A.P a b)) = symbol tag-base <> basis (B.P a b)
label (A.base (A.S a b c)) = symbol tag-base <> basis (B.S a b c)
label (A.classifier h) = symbol tag-classifier <> basis h
label (A.stage h) = symbol tag-stage <> scheme h
label (A.I1 a) = basis (B.I1 a)
label (A.I6 a b) = basis (B.I6 a b)
label (A.I7 a b) = basis (B.I7 a b)
label (A.P3 a b c) = basis (B.P3 a b c)

code : T.Code n → Block
code (T.universe i) = symbol tag-universe <> number i
code (T.atom h) = symbol tag-atom <> label h
code (T.var i) = symbol tag-slot <> number (S.index i)
code (T.application a b D E f x) = symbol tag-application <> number a <> number b <> code D <> code E <> code f <> code x

private
  two : (a b : Nat) → count (number a) + count (number b) ≡ suc a + suc b
  two a b = cong₂ _+_ (number-count a) (number-count b)
  three : (a b c : Nat) → count (number a) + (count (number b) + count (number c)) ≡ suc a + (suc b + suc c)
  three a b c = cong₂ _+_ (number-count a) (two b c)

basis-count : (h : B.Atom) → count (basis h) ≡ P.basis-size h
basis-count (B.K a b) = cong suc (two a b)
basis-count (B.P a b) = cong suc (two a b)
basis-count (B.S a b c) = cong suc (three a b c)
basis-count (B.I1 a) = cong suc (number-count a)
basis-count (B.I6 a b) = cong suc (two a b)
basis-count (B.I7 a b) = cong suc (two a b)
basis-count (B.P3 a b c) = cong suc (three a b c)

scheme-count : (h : S.Scheme) → count (scheme h) ≡ P.scheme-size h
scheme-count (S.full h e) = cong suc (cong₂ _+_ (basis-count h) (number-count (S.index e)))
scheme-count (S.sort-tail h k e d) = cong suc (cong₂ _+_ (basis-count h) (three (S.index k) (S.index e) d))
scheme-count (S.domain-prefix h j e) = cong suc (cong₂ _+_ (basis-count h) (two (S.index j) (S.index e)))

label-count : (h : A.CatalogueAtom) → count (label h) ≡ P.atom-size h
label-count (A.base (A.K a b)) = cong suc (basis-count (B.K a b))
label-count (A.base (A.P a b)) = cong suc (basis-count (B.P a b))
label-count (A.base (A.S a b c)) = cong suc (basis-count (B.S a b c))
label-count (A.classifier h) = cong suc (basis-count h)
label-count (A.stage h) = cong suc (scheme-count h)
label-count (A.I1 a) = basis-count (B.I1 a)
label-count (A.I6 a b) = basis-count (B.I6 a b)
label-count (A.I7 a b) = basis-count (B.I7 a b)
label-count (A.P3 a b c) = basis-count (B.P3 a b c)

code-count : (t : T.Code n) → count (code t) ≡ P.size t
code-count (T.universe i) = cong suc (number-count i)
code-count (T.atom h) = cong suc (label-count h)
code-count (T.var i) = cong suc (number-count (S.index i))
code-count (T.application a b D E f x) = cong suc
  (cong₂ _+_ (number-count a) (cong₂ _+_ (number-count b)
    (cong₂ _+_ (code-count D) (cong₂ _+_ (code-count E) (cong₂ _+_ (code-count f) (code-count x))))))

serialize : T.Code n → List Symbol
serialize t = put (code t) []

serialized-length : (t : T.Code n) → length (serialize t) ≡ P.size t
serialized-length t = sized (code t) [] ∙ +-zero (count (code t)) ∙ code-count t
