{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCanonicalSupport where

-- An exact syntactic invariant of the annotated compiler.  All annotation
-- children are included; in particular this implies the runtime invariant.
-- No native typing or realization premise occurs in this module.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Empty using (⊥)
import CatalogueBasis as B
import CatalogueStages as St
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryAnnotatedOpening as O
import CombinatoryPrefixReannotation as P
import CombinatoryCanonicalAtoms as Atom
import CombinatoryCanonicalStages as Canonical
private module T = A.Syntax A.CatalogueAtom
private variable m n : Nat

truth : Bool → Set
truth true = Unit
truth false = ⊥

first-five : Fin 6 → Bool
first-five i = St.fin-cases (λ _ → Bool) i true (λ i →
  St.fin-cases (λ _ → Bool) i true (λ i →
  St.fin-cases (λ _ → Bool) i true (λ i →
  St.fin-cases (λ _ → Bool) i true (λ i →
  St.fin-cases (λ _ → Bool) i true (λ _ → false)))))

allowed : A.CatalogueAtom → Bool
allowed (A.stage (St.domain-prefix (B.S a b c) j e)) = first-five j
allowed _ = true

Safe : A.CatalogueAtom → Set
Safe h = truth (allowed h)

data All {n : Nat} : T.Code n → Set where
  universe : ∀ i → All (T.universe i)
  atom : ∀ {h} → Safe h → All (T.atom h)
  var : ∀ i → All (T.var i)
  application : ∀ {a b} {D E f x : T.Code n} → All D → All E → All f → All x
    → All (T.application a b D E f x)

both : Bool → Bool → Bool
both true b = b
both false b = false

check : T.Code n → Bool
check (T.universe i) = true
check (T.atom h) = allowed h
check (T.var i) = true
check (T.application a b D E f x) = both (check D) (both (check E) (both (check f) (check x)))

split : ∀ a b → truth (both a b) → Σ (truth a) (λ _ → truth b)
split true b p = tt , p
split false b ()

checked : (t : T.Code n) → truth (check t) → All t
checked (T.universe i) p = universe i
checked (T.atom h) p = atom p
checked (T.var i) p = var i
checked (T.application a b D E f x) p = application (checked D (fst p₁))
  (checked E (fst p₂)) (checked f (fst p₃)) (checked x (snd p₃))
  where
  p₁ = split (check D) (both (check E) (both (check f) (check x))) p
  p₂ = split (check E) (both (check f) (check x)) (snd p₁)
  p₃ = split (check f) (check x) (snd p₂)

rename : (ρ : Fin m → Fin n) {t : T.Code m} → All t → All (T.rename ρ t)
rename ρ (universe i) = universe i
rename ρ (atom p) = atom p
rename ρ (var i) = var (ρ i)
rename ρ (application D E f x) = application (rename ρ D) (rename ρ E) (rename ρ f) (rename ρ x)

replace : (σ : Fin m → T.Code n) → (∀ i → All (σ i)) → {t : T.Code m} → All t → All (O.replace σ t)
replace σ p (universe i) = universe i
replace σ p (atom h) = atom h
replace σ p (var i) = p i
replace σ p (application D E f x) = application (replace σ p D) (replace σ p E) (replace σ p f) (replace σ p x)

slots : T.Code n → (Fin m → T.Code n) → Fin (suc m) → T.Code n
slots t σ i = St.fin-cases (λ _ → T.Code _) i t σ
slots-all : {t : T.Code n} {σ : Fin m → T.Code n} → All t → (∀ i → All (σ i)) → ∀ i → All (slots t σ i)
slots-all {t = t} {σ} p q i = St.fin-cases (λ i → All (slots t σ i)) i p q

constant : (a b : Nat) {D E t : T.Code n} → All D → All E → All t → All (C.constant a b D E t)
constant {n = n} a b {D} {E} {t} p q r = replace σ ps (checked template tt)
  where
  σ : Fin 3 → T.Code n
  σ = slots D (slots E (slots t (λ ())))
  ps = slots-all p (slots-all q (slots-all r (λ ())))
  template : T.Code 3
  template = C.constant a b (T.var fzero) (T.var (fsuc fzero)) (T.var (fsuc (fsuc fzero)))

identity : (a : Nat) {D : T.Code n} → All D → All (C.identity a D)
identity a {D} p = replace (slots {m = zero} D (λ ())) (slots-all p (λ ()))
  (checked (C.identity a (T.var fzero)) tt)

apply : (a b c : Nat) {D E F f x : T.Code n} → All D → All E → All F → All f → All x
  → All (C.application a b c D E F f x)
apply {n = n} a b c {D} {E} {F} {f} {x} p q r s t = replace σ ps (checked template tt)
  where
  σ : Fin 5 → T.Code n
  σ = slots D (slots E (slots F (slots f (slots x (λ ())))))
  ps = slots-all p (slots-all q (slots-all r (slots-all s (slots-all t (λ ())))))
  template : T.Code 5
  template = C.application a b c (T.var fzero) (T.var (fsuc fzero))
    (T.var (fsuc (fsuc fzero))) (T.var (fsuc (fsuc (fsuc fzero))))
    (T.var (fsuc (fsuc (fsuc (fsuc fzero)))))

classifier : (h : A.CatalogueAtom) → All (A.classifier-program h)
classifier (A.base (A.K a b)) = atom tt
classifier (A.base (A.P a b)) = atom tt
classifier (A.base (A.S a b c)) = atom tt
classifier (A.classifier h) = universe _
classifier (A.stage (St.full h e)) = atom tt
classifier (A.stage (St.sort-tail h k e d)) = atom tt
classifier (A.stage (St.domain-prefix h j e)) = atom tt
classifier (A.I1 a) = atom tt
classifier (A.I6 a b) = atom tt
classifier (A.I7 a b) = atom tt
classifier (A.P3 a b c) = atom tt

Context : C.Context n → Set
Context Γ = ∀ i → All (snd (Γ i))

empty : Context Atom.empty
empty ()

extend : (Γ : C.Context n) (a : Nat) (D : T.Code n) → Context Γ → All D → Context (Atom.extend Γ a D)
extend Γ a D hΓ hD i = St.fin-cases (λ i → All (snd (Atom.extend Γ a D i))) i
  (rename fsuc hD) (λ j → rename fsuc (hΓ j))

compile : (Γ : C.Context n) (a : Nat) (D : T.Code n) (t : T.Code (suc n))
  → Context Γ → All D → All t → All (C.compile-fixed Γ a D t)
compile Γ a D ._ hΓ hD (universe i) = constant zero a (universe zero) hD (universe i)
compile Γ a D ._ hΓ hD (atom {h = h} p) = constant (A.catalogue-rank h) a
  (rename (λ ()) (classifier h)) hD (atom p)
compile Γ a D ._ hΓ hD (var i) = St.fin-cases
  (λ i → All (C.compile-fixed Γ a D (T.var i))) i (identity a hD)
  (λ j → constant (fst (Γ j)) a (hΓ j) hD (var j))
compile Γ a D ._ hΓ hD (application {a = b} {b = c} {D = E} {E = F} {f = f} {x = x} p q r s) =
  apply a b c hD (compile Γ a D E hΓ hD p) (compile Γ a D F hΓ hD q)
    (compile Γ a D f hΓ hD r) (compile Γ a D x hΓ hD s)

product-prefix : (a b : Nat) {D E : T.Code n} → All D → All E → All
  (P.annotated (P.original (B.P a b)) (P.snoc (P.snoc P.empty D) E))
product-prefix {n = n} a b {D} {E} p q = replace σ ps (checked template tt)
  where
  σ : Fin 2 → T.Code n
  σ = slots D (slots E (λ ()))
  ps = slots-all p (slots-all q (λ ()))
  template : T.Code 2
  template = P.annotated (P.original (B.P a b))
    (P.snoc (P.snoc P.empty (T.var fzero)) (T.var (fsuc fzero)))

product : (Γ : C.Context n) (a b : Nat) (D : T.Code n) (E : T.Code (suc n))
  → Context Γ → All D → All E → All (Atom.product Γ a b D E)
product Γ a b D E hΓ hD hE = product-prefix a b hD (compile Γ a D E hΓ hD hE)

data Telescope {n : Nat} : ∀ {k r} {rs : St.Ranks k} → Canonical.Telescope n rs r → Set where
  end : ∀ {r t} → All t → Telescope (Canonical.end {r = r} t)
  bind : ∀ {k a r} {rs : St.Ranks k} {D : T.Code n} {ts : Canonical.Telescope (suc n) rs r}
    → All D → Telescope ts → Telescope (Canonical.bind {a = a} D ts)

module Generic (build : Atom.FunctionBuilder) (make-product : Atom.ProductBuilder)
  (build-safe : ∀ {n} (Γ : C.Context n) (a : Nat) (D : T.Code n) (t : T.Code (suc n))
    → Context Γ → All D → All t → All (build Γ a D t))
  (product-safe : ∀ {n} (Γ : C.Context n) (a b : Nat) (D : T.Code n) (t : T.Code (suc n))
    → Context Γ → All D → All t → All (make-product Γ a b D t)) where
  private module Codes = Atom.WithBuilder build make-product

  module Distribution (a b c : Nat) where
    private module D = Codes.Distribution a b c
    Γ₁ : Context D.Γ₁
    Γ₁ = extend Atom.empty zero (T.universe a) empty (universe a)
    Btype : All D.Btype
    Btype = product-safe D.Γ₁ a zero _ _ Γ₁ (var fzero) (universe b)
    Γ₂ : Context D.Γ₂
    Γ₂ = extend D.Γ₁ (suc a) D.Btype Γ₁ Btype
    ΓBx : Context D.ΓBx
    ΓBx = extend D.Γ₂ a _ Γ₂ (var (fsuc fzero))
    BxC : All D.BxC
    BxC = application (var (fsuc (fsuc fzero)))
      (build-safe D.ΓBx a _ _ ΓBx (var (fsuc (fsuc fzero))) (universe b))
      (var (fsuc fzero)) (var fzero)
    Cbody : All D.Cbody
    Cbody = product-safe D.ΓBx b zero _ _ ΓBx BxC (universe c)
    Cfamily : All D.Cfamily
    Cfamily = build-safe D.Γ₂ a _ _ Γ₂ (var (fsuc fzero)) Cbody
    Ctype : All D.Ctype
    Ctype = product-safe D.Γ₂ a (suc b) _ _ Γ₂ (var (fsuc fzero)) Cbody
    Γ₃ : Context D.Γ₃
    Γ₃ = extend D.Γ₂ (max (suc a) (suc b)) D.Ctype Γ₂ Ctype
    ΓFx : Context D.ΓFx
    ΓFx = extend D.Γ₃ a _ Γ₃ (var (fsuc (fsuc fzero)))
    BxF : All D.BxF
    BxF = application (var (fsuc (fsuc (fsuc fzero))))
      (build-safe D.ΓFx a _ _ ΓFx (var (fsuc (fsuc (fsuc fzero)))) (universe b))
      (var (fsuc (fsuc fzero))) (var fzero)
    CxF : All D.CxF
    CxF = application (var (fsuc (fsuc (fsuc fzero)))) (rename fsuc (rename fsuc Cfamily))
      (var (fsuc fzero)) (var fzero)
    ΓFxy : Context D.ΓFxy
    ΓFxy = extend D.ΓFx b D.BxF ΓFx BxF
    CxyF : All D.CxyF
    CxyF = application (rename fsuc BxF)
      (build-safe D.ΓFxy b _ _ ΓFxy (rename fsuc BxF) (universe c))
      (rename fsuc CxF) (var fzero)
    Fbody : All D.Fbody
    Fbody = product-safe D.ΓFx b c _ _ ΓFx BxF CxyF
    Ftype : All D.Ftype
    Ftype = product-safe D.Γ₃ a (max (suc b) c) _ _ Γ₃ (var (fsuc (fsuc fzero))) Fbody
    Γ₄ : Context D.Γ₄
    Γ₄ = extend D.Γ₃ (max (suc a) (max (suc b) c)) D.Ftype Γ₃ Ftype
    ΓGx : Context D.ΓGx
    ΓGx = extend D.Γ₄ a _ Γ₄ (var (fsuc (fsuc (fsuc fzero))))
    BxG : All D.BxG
    BxG = application (var (fsuc (fsuc (fsuc (fsuc fzero)))))
      (build-safe D.ΓGx a _ _ ΓGx (var (fsuc (fsuc (fsuc (fsuc fzero))))) (universe b))
      (var (fsuc (fsuc (fsuc fzero)))) (var fzero)
    Gtype : All D.Gtype
    Gtype = product-safe D.Γ₄ a b _ _ Γ₄ (var (fsuc (fsuc (fsuc fzero)))) BxG


  term : ∀ {k r} {rs : St.Ranks k} (Γ : C.Context n) (ts : Canonical.Telescope n rs r)
    → Context Γ → Telescope ts → All (Canonical.WithBuilder.term build make-product Γ ts)
  term Γ ._ hΓ (end {t = t} p) = p
  term {r = r} Γ ._ hΓ (bind {a = a} {rs = rs} {D = D} {ts = ts} p q) =
    product-safe Γ a (St.product-rank rs r) D _ hΓ p (term (Atom.extend Γ a D) ts (extend Γ a D hΓ p) q)

  exposed : ∀ {k r} {rs : St.Ranks k} (Γ : C.Context n) (ts : Canonical.Telescope n rs r)
    (e : Fin (suc k)) → Context Γ → Telescope ts
    → All (Canonical.WithBuilder.exposed build make-product Γ ts e)
  exposed Γ ._ e hΓ (end {t = t} p) = p
  exposed Γ ._ e hΓ (bind {a = a} {rs = rs} {D = D} {ts = ts} p q) =
    St.fin-cases (λ e → All (Canonical.WithBuilder.exposed build make-product Γ (Canonical.bind {a = a} D ts) e)) e
      (term Γ (Canonical.bind D ts) hΓ (bind p q))
      (λ j → build-safe Γ a D _ hΓ p (exposed (Atom.extend Γ a D) ts j (extend Γ a D hΓ p) q))

  fifth : (a b c : Nat) (e : Fin 6) → All (Canonical.WithBuilder.stage build make-product
    (St.domain-prefix (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) e))
  fifth a b c e = exposed Atom.empty (Canonical.domain-telescope (Canonical.WithBuilder.fixed build make-product (B.S a b c)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) e empty
    (bind (universe a) (bind (Distribution.Btype a b c) (bind (Distribution.Ctype a b c)
      (bind (Distribution.Ftype a b c) (bind (Distribution.Gtype a b c)
        (end (var (fsuc (fsuc (fsuc (fsuc fzero)))))))))))

open Generic C.compile-fixed Atom.product compile product public using (fifth)
