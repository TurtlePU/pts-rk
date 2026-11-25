{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryPureRenaming where

-- Renaming commutes with actual annotated prefix and bracket construction,
-- including all domain/family metadata. This is a theorem of finite source
-- data; it does not interpret terms in the QIIRT or native syntax.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Maybe using (Maybe; just; nothing)
import CatalogueStages as St
import CatalogueBasis as B
import CombinatoryAnnotatedCode as A
import CombinatoryPrefixReannotation as P
import CombinatoryAnnotatedBracket as C
private module T = A.Syntax A.CatalogueAtom
private variable l m n : Nat

arguments : (Fin m → Fin n) → P.Arguments m → P.Arguments n
arguments ρ P.empty = P.empty
arguments ρ (P.snoc xs x) = P.snoc (arguments ρ xs) (T.rename ρ x)

length : (ρ : Fin m → Fin n) (xs : P.Arguments m) → P.length (arguments ρ xs) ≡ P.length xs
length ρ P.empty = refl
length ρ (P.snoc xs x) = cong suc (length ρ xs)

private
  map-choose : {X Y Z : Set} (f : Y → Z) (p : Maybe X) (g : X → Maybe Y)
    → St.map-maybe f (P.choose p g) ≡ P.choose p (λ x → St.map-maybe f (g x))
  map-choose f nothing g = refl
  map-choose f (just x) g = refl

  map-join : (ρ : Fin m → Fin n) (a b : Nat) (D E f : Maybe (T.Code m)) (x : T.Code m)
    → St.map-maybe (T.rename ρ) (P.join a b D E f x)
      ≡ P.join a b (St.map-maybe (T.rename ρ) D) (St.map-maybe (T.rename ρ) E)
          (St.map-maybe (T.rename ρ) f) (T.rename ρ x)
  map-join ρ a b nothing E f x = refl
  map-join ρ a b (just D) nothing f x = refl
  map-join ρ a b (just D) (just E) nothing x = refl
  map-join ρ a b (just D) (just E) (just f) x = refl

annotate : (ρ : Fin m → Fin n) (h : P.Head) (xs : P.Arguments m)
  → St.map-maybe (T.rename ρ) (P.annotate h xs) ≡ P.annotate h (arguments ρ xs)
annotate ρ h P.empty = refl
annotate {m = m} {n = n} ρ h (P.snoc xs x) = map-choose (T.rename ρ) pos old
  ∙ cong (P.choose pos) (funExt (λ j → map-join ρ (a j) (b j)
      (P.annotate (P.domain c j) xs) (P.annotate (P.family c j) xs) (P.annotate h xs) x
      ∙ λ i → P.join (a j) (b j) (annotate ρ (P.domain c j) xs i)
          (annotate ρ (P.family c j) xs i) (annotate ρ h xs i) (T.rename ρ x)))
  ∙ cong (λ count → P.choose (P.position (P.arity c) count) new) (sym (length ρ xs))
  where
  c : P.Classifier
  c = P.classifier h
  pos : Maybe (Fin (P.arity c))
  pos = P.position (P.arity c) (P.length xs)
  a b : Fin (P.arity c) → Nat
  a = St.domain-rank (P.ranks c)
  b = λ j → St.suffix-rank (P.ranks c) (P.tail-rank c) (fsuc j)
  old : Fin (P.arity c) → Maybe (T.Code m)
  old = λ j → P.join (a j) (b j) (P.annotate (P.domain c j) xs)
    (P.annotate (P.family c j) xs) (P.annotate h xs) x
  new : Fin (P.arity c) → Maybe (T.Code n)
  new = λ j → P.join (a j) (b j) (P.annotate (P.domain c j) (arguments ρ xs))
    (P.annotate (P.family c j) (arguments ρ xs)) (P.annotate h (arguments ρ xs)) (T.rename ρ x)

private
  map-extract : (ρ : Fin m → Fin n) (d : T.Code m) (t : Maybe (T.Code m))
    → T.rename ρ (P.extract d t) ≡ P.extract (T.rename ρ d) (St.map-maybe (T.rename ρ) t)
  map-extract ρ d nothing = refl
  map-extract ρ d (just t) = refl

annotated : (ρ : Fin m → Fin n) (h : P.Head) (xs : P.Arguments m)
  → T.rename ρ (P.annotated h xs) ≡ P.annotated h (arguments ρ xs)
annotated ρ h xs = map-extract ρ (T.atom (P.label h)) (P.annotate h xs)
  ∙ cong (P.extract (T.atom (P.label h))) (annotate ρ h xs)

constant : (ρ : Fin m → Fin n) (a b : Nat) (D E t : T.Code m)
  → T.rename ρ (C.constant a b D E t) ≡ C.constant a b (T.rename ρ D) (T.rename ρ E) (T.rename ρ t)
constant ρ a b D E t = annotated ρ (P.original (B.K a b)) (P.snoc (P.snoc (P.snoc P.empty D) E) t)

identity : (ρ : Fin m → Fin n) (a : Nat) (D : T.Code m)
  → T.rename ρ (C.identity a D) ≡ C.identity a (T.rename ρ D)
identity ρ a D = annotated ρ (P.original (B.I1 a)) (P.snoc P.empty D)

application : (ρ : Fin m → Fin n) (a b c : Nat) (D E F f x : T.Code m)
  → T.rename ρ (C.application a b c D E F f x)
    ≡ C.application a b c (T.rename ρ D) (T.rename ρ E) (T.rename ρ F) (T.rename ρ f) (T.rename ρ x)
application ρ a b c D E F f x = annotated ρ (P.original (B.S a b c))
  (P.snoc (P.snoc (P.snoc (P.snoc (P.snoc P.empty D) E) F) f) x)

rename-compose : (ρ : Fin l → Fin m) (σ : Fin m → Fin n) (t : T.Code l)
  → T.rename σ (T.rename ρ t) ≡ T.rename (λ i → σ (ρ i)) t
rename-compose ρ σ (T.universe i) = refl
rename-compose ρ σ (T.atom h) = refl
rename-compose ρ σ (T.var i) = refl
rename-compose ρ σ (T.application a b D E f x) = λ i → T.application a b
  (rename-compose ρ σ D i) (rename-compose ρ σ E i) (rename-compose ρ σ f i) (rename-compose ρ σ x i)

rename-closed : (ρ : Fin m → Fin n) (t : T.Code zero)
  → T.rename ρ (T.rename (λ ()) t) ≡ T.rename (λ ()) t
rename-closed ρ t = rename-compose (λ ()) ρ t ∙ cong (λ ρ → T.rename ρ t) (funExt (λ ()))

lift : (Fin m → Fin n) → Fin (suc m) → Fin (suc n)
lift ρ i = St.fin-cases (λ _ → Fin _) i fzero (λ j → fsuc (ρ j))

compile : (cls : C.Classifiers) (Γ : C.Context m) (Δ : C.Context n) (ρ : Fin m → Fin n)
  → (∀ i → Δ (ρ i) ≡ (fst (Γ i) , T.rename ρ (snd (Γ i))))
  → (a : Nat) (D : T.Code m) (body : T.Code (suc m))
  → T.rename ρ (C.compile cls Γ a D body) ≡ C.compile cls Δ a (T.rename ρ D) (T.rename (lift ρ) body)
compile cls Γ Δ ρ square a D (T.universe i) = constant ρ zero a (T.universe zero) D (T.universe i)
compile cls Γ Δ ρ square a D (T.atom h) = constant ρ (A.catalogue-rank h) a (T.rename (λ ()) (cls h)) D (T.atom h)
  ∙ cong (λ B → C.constant (A.catalogue-rank h) a B (T.rename ρ D) (T.atom h)) (rename-closed ρ (cls h))
compile cls Γ Δ ρ square a D (T.var i) = St.fin-cases
  (λ i → T.rename ρ (C.compile cls Γ a D (T.var i))
    ≡ C.compile cls Δ a (T.rename ρ D) (T.var (lift ρ i))) i
  (identity ρ a D)
  (λ j → constant ρ (fst (Γ j)) a (snd (Γ j)) D (T.var j)
    ∙ cong (λ entry → C.constant (fst entry) a (snd entry) (T.rename ρ D) (T.var (ρ j))) (sym (square j)))
compile cls Γ Δ ρ square a D (T.application b c E F f x) =
  application ρ a b c D (C.compile cls Γ a D E) (C.compile cls Γ a D F)
    (C.compile cls Γ a D f) (C.compile cls Γ a D x)
  ∙ λ i → C.application a b c (T.rename ρ D) (compile cls Γ Δ ρ square a D E i)
      (compile cls Γ Δ ρ square a D F i) (compile cls Γ Δ ρ square a D f i) (compile cls Γ Δ ρ square a D x i)

import CombinatoryCanonicalAtoms as Atoms

product : (Γ : C.Context m) (Δ : C.Context n) (ρ : Fin m → Fin n)
  → (∀ i → Δ (ρ i) ≡ (fst (Γ i) , T.rename ρ (snd (Γ i))))
  → (a b : Nat) (D : T.Code m) (body : T.Code (suc m))
  → T.rename ρ (Atoms.product Γ a b D body)
    ≡ Atoms.product Δ a b (T.rename ρ D) (T.rename (lift ρ) body)
product Γ Δ ρ square a b D body =
  annotated ρ (P.original (B.P a b)) (P.snoc (P.snoc P.empty D) (C.compile-fixed Γ a D body))
  ∙ cong (λ F → P.annotated (P.original (B.P a b)) (P.snoc (P.snoc P.empty (T.rename ρ D)) F))
    (compile A.classifier-program Γ Δ ρ square a D body)
