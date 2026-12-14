{-# OPTIONS --cubical --safe --guardedness #-}
module NativeCatalogueTelescope where

-- Proof-side telescopes for the fixed catalogue. Source atom parameters are
-- CatalogueStages.Scheme only; generic helpers here add no source constructor.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Maybe using (Maybe; just; nothing)
open import Cubical.Data.Unit using (Unit; tt)
import BoundedReduction as Raw
import NativeTyping as Native
import NativeAlgebra as Algebra
import NativeCombinators as Atom
import NativeCatalogueAtoms as Catalogue
import NativeIdentityCatalogue as Identity
import CatalogueBasis as Basis
open import CatalogueStages public

private
  variable n k r : Nat

data Telescope (n : Nat) : ∀ {k} → Ranks k → Nat → Set where
  end : ∀ {r} → Native.Term n → Telescope n [] r
  bind : ∀ {k a r} {rs : Ranks k} → Native.Term n → Telescope (suc n) rs r
    → Telescope n (a ∷ rs) r

term : {rs : Ranks k} → Telescope n rs r → Native.Term n
term (end T) = T
term (bind A ts) = Raw.pi A (term ts)

Typed : (Γ : Native.Context n) {rs : Ranks k} → Telescope n rs r → Set
Typed Γ (end {r = r} T) = Native.Typ Γ T (Raw.U r)
Typed Γ (bind {a = a} A ts) = Native.Typ Γ A (Raw.U a) × Typed (Native.extend Γ A) ts

term-typed : {Γ : Native.Context n} {rs : Ranks k} (ts : Telescope n rs r)
  → Typed Γ ts → Native.Typ Γ (term ts) (Raw.U (product-rank rs r))
term-typed (end T) h = h
term-typed (bind A ts) (hA , hs) = Native.product hA (term-typed ts hs)

cut : {rs : Ranks k} (ts : Telescope n rs r) (j : Fin (suc k)) (d : Nat)
  → Telescope n (take-ranks rs j) zero
cut (end T) j d = Algebra.fin-cases (λ j → Telescope _ (take-ranks [] j) zero) j
  (end (Raw.U d)) (λ ())
cut {rs = a ∷ rs} (bind A ts) j d = Algebra.fin-cases
  (λ j → Telescope _ (take-ranks (a ∷ rs) j) zero) j
  (end (Raw.U d)) (λ q → bind A (cut ts q d))

cut-typed : {Γ : Native.Context n} {rs : Ranks k} (ts : Telescope n rs r)
  → Typed Γ ts → (j : Fin (suc k)) (d : Nat) → Typed Γ (cut ts j d)
cut-typed {Γ = Γ} (end {r = r} T) ht j d = Algebra.fin-cases (λ j → Typed Γ (cut (end {r = r} T) j d)) j
  (Native.universe d) (λ ())
cut-typed {Γ = Γ} (bind A ts) (hA , hs) j d =
  Algebra.fin-cases (λ j → Typed Γ (cut (bind A ts) j d)) j
    (Native.universe d) (λ q → hA , cut-typed ts hs q d)

exposed : {rs : Ranks k} → Telescope n rs r → Fin (suc k) → Native.Term n
exposed (end T) e = T
exposed (bind A ts) e = Raw.caseFin e (Raw.pi A (term ts)) (λ q → Raw.lam A (exposed ts q))

exposed-type : {rs : Ranks k} → Telescope n rs r → Fin (suc k) → Native.Term n
exposed-type {r = r} (end T) e = Raw.U r
exposed-type {r = r} {rs = a ∷ rs} (bind A ts) e = Raw.caseFin e
  (Raw.U (max (suc a) (product-rank rs r))) (λ q → Raw.pi A (exposed-type ts q))

exposed-typed : {Γ : Native.Context n} {rs : Ranks k} (ts : Telescope n rs r)
  → Typed Γ ts → (e : Fin (suc k)) → Native.Typ Γ (exposed ts e) (exposed-type ts e)
exposed-typed (end T) ht e = ht
exposed-typed {Γ = Γ} (bind A ts) (hA , hs) e = Raw.caseFin-rel (Native.Typ Γ) e
  (Raw.pi A (term ts)) (λ q → Raw.lam A (exposed ts q)) _
  (λ q → Raw.pi A (exposed-type ts q))
  (Native.product hA (term-typed ts hs)) (λ q → Native.abstraction hA (exposed-typed ts hs q))

type-as-prefix : {rs : Ranks k} (ts : Telescope n rs r) (e : Fin (suc k))
  → exposed-type ts e ≡ term (cut ts e (suffix-rank rs r e))
type-as-prefix {r = r} (end T) e = Algebra.fin-cases
  (λ e → exposed-type (end {r = r} T) e ≡ term (cut (end {r = r} T) e (suffix-rank [] r e))) e
  refl (λ ())
type-as-prefix {r = r} {rs = a ∷ rs} (bind A ts) e = Algebra.fin-cases
  (λ e → exposed-type (bind {a = a} A ts) e
    ≡ term (cut (bind {a = a} A ts) e (suffix-rank (a ∷ rs) r e))) e
  refl (λ q → cong (Raw.pi A) (type-as-prefix ts q))

exposed-type-typed : {Γ : Native.Context n} {rs : Ranks k} (ts : Telescope n rs r)
  → Typed Γ ts → (e : Fin (suc k))
  → Native.Typ Γ (exposed-type ts e) (Raw.U (prefix-rank rs e))
exposed-type-typed {r = r} {Γ = Γ} {rs = rs} ts ht e = subst
  (λ T → Native.Typ Γ T (Raw.U (prefix-rank rs e))) (sym (type-as-prefix ts e))
  (term-typed (cut ts e (suffix-rank rs r e)) (cut-typed ts ht e (suffix-rank rs r e)))

exposed-zero : {rs : Ranks k} (ts : Telescope n rs r) → exposed ts fzero ≡ term ts
exposed-zero (end T) = refl
exposed-zero (bind A ts) = refl

type-zero : {rs : Ranks k} (ts : Telescope n rs r)
  → exposed-type ts fzero ≡ Raw.U (product-rank rs r)
type-zero (end T) = refl
type-zero (bind A ts) = refl

cut-compose-term : {rs : Ranks k} (ts : Telescope n rs r) (j : Fin (suc k))
  (e : Fin (suc (index j))) (d d′ : Nat)
  → term (cut (cut ts j d) e d′) ≡ term (cut ts (prefix-index j e) d′)
cut-compose-term (end {r = r} T) j = Algebra.fin-cases
  (λ j → (e : Fin (suc (index j))) (d d′ : Nat)
    → term (cut (cut (end {r = r} T) j d) e d′)
      ≡ term (cut (end {r = r} T) (prefix-index j e) d′)) j
  (λ e d d′ → Algebra.fin-cases
    (λ e → term (cut (end {r = zero} (Raw.U d)) e d′) ≡ Raw.U d′) e refl (λ ()))
  (λ ())
cut-compose-term {rs = a ∷ rs} (bind A ts) j = Algebra.fin-cases
  (λ j → (e : Fin (suc (index j))) (d d′ : Nat)
    → term (cut (cut (bind {a = a} A ts) j d) e d′)
      ≡ term (cut (bind {a = a} A ts) (prefix-index j e) d′)) j
  (λ e d d′ → Algebra.fin-cases
    (λ e → term (cut (end {r = zero} (Raw.U d)) e d′) ≡ Raw.U d′) e refl (λ ()))
  (λ q e d d′ → Algebra.fin-cases
    (λ e → term (cut (bind {a = a} A (cut ts q d)) e d′)
      ≡ term (cut (bind {a = a} A ts) (prefix-index (fsuc q) e) d′)) e
    refl (λ z → cong (Raw.pi A) (cut-compose-term ts q z d d′)))

domain-telescope : {rs : Ranks k} (ts : Telescope n rs r) (j : Fin k)
  → Telescope n (domain-prefix-ranks rs j) (domain-rank rs j)
domain-telescope (end T) ()
domain-telescope {rs = a ∷ rs} (bind A ts) j = Algebra.fin-cases
  (λ j → Telescope _ (domain-prefix-ranks (a ∷ rs) j) (domain-rank (a ∷ rs) j)) j
  (end A) (λ q → bind A (domain-telescope ts q))

domain-typed : {Γ : Native.Context n} {rs : Ranks k} (ts : Telescope n rs r)
  → Typed Γ ts → (j : Fin k) → Typed Γ (domain-telescope ts j)
domain-typed (end T) ht ()
domain-typed {Γ = Γ} {rs = a ∷ rs} (bind A ts) (hA , hs) j = Algebra.fin-cases
  (λ j → Typed Γ (domain-telescope (bind {a = a} A ts) j)) j hA
  (λ q → hA , domain-typed ts hs q)

domain-cut-term : {rs : Ranks k} (ts : Telescope n rs r) (j : Fin k)
  (e : Fin (suc (index j))) (d : Nat)
  → term (cut (domain-telescope ts j) e d) ≡ term (cut ts (domain-prefix-index j e) d)
domain-cut-term (end T) ()
domain-cut-term {rs = a ∷ rs} (bind A ts) j = Algebra.fin-cases
  (λ j → (e : Fin (suc (index j))) (d : Nat)
    → term (cut (domain-telescope (bind {a = a} A ts) j) e d)
      ≡ term (cut (bind {a = a} A ts) (domain-prefix-index j e) d)) j
  (λ e d → Algebra.fin-cases
    (λ e → term (cut (end {r = a} A) e d) ≡ Raw.U d) e refl (λ ()))
  (λ q e d → Algebra.fin-cases
    (λ e → term (cut (bind {a = a} A (domain-telescope ts q)) e d)
      ≡ term (cut (bind {a = a} A ts) (domain-prefix-index (fsuc q) e) d)) e
    refl (λ u → cong (Raw.pi A) (domain-cut-term ts q u d)))

private
  v0 : Native.Term (suc n)
  v0 = Raw.var fzero
  v1 : Native.Term (suc (suc n))
  v1 = Raw.var (fsuc fzero)
  v2 : Native.Term (suc (suc (suc n)))
  v2 = Raw.var (fsuc (fsuc fzero))
  v3 : Native.Term (suc (suc (suc (suc n))))
  v3 = Raw.var (fsuc (fsuc (fsuc fzero)))
  v4 : Native.Term (suc (suc (suc (suc (suc n)))))
  v4 = Raw.var (fsuc (fsuc (fsuc (fsuc fzero))))

  infixl 30 _·_
  _·_ : Native.Term n → Native.Term n → Native.Term n
  _·_ = Raw.app

fixed : (h : Basis.Atom) → Telescope n (domain-ranks h) (tail-rank h)
fixed (Basis.K a b) = bind (Raw.U a) (bind (Raw.U b) (bind v1 (bind v1 (end v3))))
fixed (Basis.P a b) = bind (Raw.U a) (bind (Raw.pi v0 (Raw.U b)) (end (Raw.U (max (suc a) b))))
fixed (Basis.S a b c) = bind (Raw.U a)
  (bind (Raw.pi v0 (Raw.U b))
    (bind (Raw.pi v1 (Raw.pi (v1 · v0) (Raw.U c)))
      (bind (Raw.pi v2 (Raw.pi (v2 · v0) (v2 · v1 · v0)))
        (bind (Raw.pi v3 (v3 · v0))
          (bind v4 (end (v3 · v0 · (v1 · v0))))))))
fixed (Basis.I1 a) = bind (Raw.U a) (bind v0 (end v1))
fixed (Basis.I6 a b) = bind (Raw.U a) (end (Raw.U (suc a)))
fixed (Basis.I7 a b) = bind (Raw.U a) (bind v0 (end (Raw.U zero)))
fixed (Basis.P3 a b c) = bind (Raw.U a) (end (Raw.U (suc (suc a))))

fixed-exact : (h : Basis.Atom) → term (fixed {n} h) ≡ Catalogue.classifier h
fixed-exact (Basis.K a b) = refl
fixed-exact (Basis.P a b) = refl
fixed-exact (Basis.S a b c) = refl
fixed-exact (Basis.I1 a) = refl
fixed-exact (Basis.I6 a b) = refl
fixed-exact (Basis.I7 a b) = refl
fixed-exact (Basis.P3 a b c) = refl

fixed-typed : (Γ : Native.Context n) (h : Basis.Atom) → Typed Γ (fixed h)
fixed-typed Γ (Basis.K a b) = Native.universe a , Native.universe b ,
  Native.lookup-var (fsuc fzero) , Native.lookup-var (fsuc fzero) ,
  Native.lookup-var (fsuc (fsuc (fsuc fzero)))
fixed-typed Γ (Basis.P a b) = Native.universe a ,
  Native.product (Native.lookup-var fzero) (Native.universe b) , Native.universe (max (suc a) b)
fixed-typed Γ (Basis.S a b c) = Native.universe a , T.BCode-sorted , T.CCode-sorted ,
  T.F-sorted , T.G-sorted , Native.lookup-var (fsuc (fsuc (fsuc (fsuc fzero)))) ,
  Native.application
    (Native.application (Native.lookup-var (fsuc (fsuc (fsuc fzero)))) (Native.lookup-var fzero))
    (Native.application (Native.lookup-var (fsuc fzero)) (Native.lookup-var fzero))
  where module T = Atom.STelescope Γ a b c
fixed-typed Γ (Basis.I1 a) = Native.universe a , Native.lookup-var fzero , Native.lookup-var (fsuc fzero)
fixed-typed Γ (Basis.I6 a b) = Native.universe a , Native.universe (suc a)
fixed-typed Γ (Basis.I7 a b) = Native.universe a , Native.lookup-var fzero , Native.universe zero
fixed-typed Γ (Basis.P3 a b c) = Native.universe a , Native.universe (suc (suc a))

subject : Scheme → Native.Term n
subject (full h e) = exposed (fixed h) e
subject (sort-tail h k e d) = exposed (cut (fixed h) k d) e
subject (domain-prefix h j e) = exposed (domain-telescope (fixed h) j) e

declared-type : Scheme → Native.Term n
declared-type (full h e) = exposed-type (fixed h) e
declared-type (sort-tail h k e d) = exposed-type (cut (fixed h) k d) e
declared-type (domain-prefix h j e) = exposed-type (domain-telescope (fixed h) j) e

scheme-typed : (Γ : Native.Context n) (s : Scheme) → Native.Typ Γ (subject s) (declared-type s)
scheme-typed Γ (full h e) = exposed-typed (fixed h) (fixed-typed Γ h) e
scheme-typed Γ (sort-tail h k e d) = exposed-typed (cut (fixed h) k d)
  (cut-typed (fixed h) (fixed-typed Γ h) k d) e
scheme-typed Γ (domain-prefix h j e) = exposed-typed (domain-telescope (fixed h) j)
  (domain-typed (fixed h) (fixed-typed Γ h) j) e

scheme-sorted : (Γ : Native.Context n) (s : Scheme)
  → Native.Typ Γ (declared-type s) (Raw.U (type-rank s))
scheme-sorted Γ (full h e) = exposed-type-typed (fixed h) (fixed-typed Γ h) e
scheme-sorted Γ (sort-tail h k e d) = exposed-type-typed (cut (fixed h) k d)
  (cut-typed (fixed h) (fixed-typed Γ h) k d) e
scheme-sorted Γ (domain-prefix h j e) = exposed-type-typed (domain-telescope (fixed h) j)
  (domain-typed (fixed h) (fixed-typed Γ h) j) e

classifier-exact : (s : Scheme) → subject {n} (classifier-code s) ≡ declared-type s
classifier-exact (full h e) = exposed-zero (cut (fixed h) e (suffix-rank (domain-ranks h) (tail-rank h) e)) ∙ sym (type-as-prefix (fixed h) e)
classifier-exact (sort-tail h k e d) = exposed-zero (cut (fixed h) (prefix-index k e)
  (suffix-rank (take-ranks (domain-ranks h) k) zero e))
  ∙ sym (cut-compose-term (fixed h) k e d (suffix-rank (take-ranks (domain-ranks h) k) zero e))
  ∙ sym (type-as-prefix (cut (fixed h) k d) e)
classifier-exact (domain-prefix h j e) = exposed-zero (cut (fixed h) (domain-prefix-index j e)
  (suffix-rank (domain-prefix-ranks (domain-ranks h) j) (domain-rank (domain-ranks h) j) e))
  ∙ sym (domain-cut-term (fixed h) j e
    (suffix-rank (domain-prefix-ranks (domain-ranks h) j) (domain-rank (domain-ranks h) j) e))
  ∙ sym (type-as-prefix (domain-telescope (fixed h) j) e)

classifier-type-exact : (s : Scheme)
  → declared-type {n} (classifier-code s) ≡ Raw.U (type-rank s)
classifier-type-exact (full h e) = type-zero (cut (fixed h) e (suffix-rank (domain-ranks h) (tail-rank h) e))
classifier-type-exact (sort-tail h k e d) = type-zero (cut (fixed h) (prefix-index k e)
  (suffix-rank (take-ranks (domain-ranks h) k) zero e))
  ∙ cong Raw.U (sym (prefix-rank-compose (domain-ranks h) k e))
classifier-type-exact (domain-prefix h j e) = type-zero (cut (fixed h) (domain-prefix-index j e)
  (suffix-rank (domain-prefix-ranks (domain-ranks h) j) (domain-rank (domain-ranks h) j) e))
  ∙ cong Raw.U (sym (domain-prefix-rank (domain-ranks h) j e))

private
  NoProductTail : {rs : Ranks k} → Telescope n rs r → Set
  NoProductTail (end T) = Identity.expose T ≡ nothing
  NoProductTail (bind A ts) = NoProductTail ts

  fixed-tail : (h : Basis.Atom) → NoProductTail (fixed {n} h)
  fixed-tail (Basis.K a b) = refl
  fixed-tail (Basis.P a b) = refl
  fixed-tail (Basis.S a b c) = refl
  fixed-tail (Basis.I1 a) = refl
  fixed-tail (Basis.I6 a b) = refl
  fixed-tail (Basis.I7 a b) = refl
  fixed-tail (Basis.P3 a b c) = refl

  cut-tail : {rs : Ranks k} (ts : Telescope n rs r) (j : Fin (suc k)) (d : Nat)
    → NoProductTail (cut ts j d)
  cut-tail (end {r = r} T) j d = Algebra.fin-cases
    (λ j → NoProductTail (cut (end {r = r} T) j d)) j refl (λ ())
  cut-tail {rs = a ∷ rs} (bind A ts) j d = Algebra.fin-cases
    (λ j → NoProductTail (cut (bind {a = a} A ts) j d)) j refl (λ q → cut-tail ts q d)

  expose-lambda : (A : Native.Term n) (b : Native.Term (suc n))
    → Identity.expose (Raw.lam A b) ≡ map-maybe (Raw.lam A) (Identity.expose b)
  expose-lambda A b with Identity.expose b
  ... | nothing = refl
  ... | just t = refl

  map-successor : {rs : Ranks k} (A : Native.Term n) (a : Nat)
    (ts : Telescope (suc n) rs r) (e : Maybe (Fin (suc k)))
    → map-maybe (exposed (bind {a = a} A ts)) (map-maybe fsuc e)
      ≡ map-maybe (Raw.lam A) (map-maybe (exposed ts) e)
  map-successor A a ts nothing = refl
  map-successor A a ts (just e) = refl

exposure-telescope : {rs : Ranks k} (ts : Telescope n rs r)
  → NoProductTail ts → (e : Fin (suc k))
  → Identity.expose (exposed ts e) ≡ map-maybe (exposed ts) (advance e)
exposure-telescope (end T) tail e = tail
exposure-telescope {rs = a ∷ rs} (bind A ts) tail e = Algebra.fin-cases
  (λ e → Identity.expose (exposed (bind {a = a} A ts) e)
    ≡ map-maybe (exposed (bind {a = a} A ts)) (advance e)) e
  (cong (λ t → just (Raw.lam A t)) (sym (exposed-zero ts)))
  (λ q → expose-lambda A (exposed ts q)
    ∙ cong (map-maybe (Raw.lam A)) (exposure-telescope ts tail q)
    ∙ sym (map-successor A a ts (advance q)))

private
  map-composition : ∀ {A B C : Set} (f : A → B) (g : B → C) (x : Maybe A)
    → map-maybe g (map-maybe f x) ≡ map-maybe (λ a → g (f a)) x
  map-composition f g nothing = refl
  map-composition f g (just x) = refl

full-exposure-exact : (h : Basis.Atom) (e : Fin (suc (arity h)))
  → Identity.expose (subject {n} (full h e)) ≡ map-maybe subject (exposure-code (full h e))
full-exposure-exact h e = exposure-telescope (fixed h) (fixed-tail h) e
  ∙ sym (map-composition (full h) subject (advance e))
sort-exposure-exact : (h : Basis.Atom) (k : Fin (suc (arity h))) (e : Fin (suc (index k))) (d : Nat)
  → Identity.expose (subject {n} (sort-tail h k e d))
    ≡ map-maybe subject (exposure-code (sort-tail h k e d))
sort-exposure-exact h k e d = exposure-telescope (cut (fixed h) k d) (cut-tail (fixed h) k d) e
  ∙ sym (map-composition (λ q → sort-tail h k q d) subject (advance e))

private
  Progress : ∀ {A : Set} → Native.Term n → (A → Native.Term n) → Maybe A → Set
  Progress t f nothing = Unit
  Progress t f (just x) = Identity.expose t ≡ just (f x)

  progress-lambda : {rs : Ranks k} (A : Native.Term n) (a : Nat)
    (ts : Telescope (suc n) rs r) (e : Fin (suc k)) (q : Maybe (Fin (suc k)))
    → Progress (exposed ts e) (exposed ts) q
    → Progress (Raw.lam A (exposed ts e)) (exposed (bind {a = a} A ts)) (map-maybe fsuc q)
  progress-lambda A a ts e nothing p = tt
  progress-lambda A a ts e (just q) p = expose-lambda A (exposed ts e)
    ∙ cong (map-maybe (Raw.lam A)) p

  exposure-progress : {rs : Ranks k} (ts : Telescope n rs r) (e : Fin (suc k))
    → Progress (exposed ts e) (exposed ts) (advance e)
  exposure-progress (end T) e = tt
  exposure-progress {rs = a ∷ rs} (bind A ts) e = Algebra.fin-cases
    (λ e → Progress (exposed (bind {a = a} A ts) e)
      (exposed (bind {a = a} A ts)) (advance e)) e
    (cong (λ t → just (Raw.lam A t)) (sym (exposed-zero ts)))
    (λ q → progress-lambda A a ts q (advance q) (exposure-progress ts q))

  progress-map : ∀ {A B : Set} (t : Native.Term n) (f : A → B) (g : B → Native.Term n) (x : Maybe A)
    → Progress t (λ a → g (f a)) x → Progress t g (map-maybe f x)
  progress-map t f g nothing p = tt
  progress-map t f g (just x) p = p

  scheme-progress : (s : Scheme) → Progress (subject {n} s) subject (exposure-code s)
  scheme-progress (full h e) = progress-map _ (full h) subject (advance e)
    (exposure-progress (fixed h) e)
  scheme-progress (sort-tail h k e d) = progress-map _ (λ q → sort-tail h k q d) subject (advance e)
    (exposure-progress (cut (fixed h) k d) e)
  scheme-progress (domain-prefix h j e) = progress-map _ (domain-prefix h j) subject (advance e)
    (exposure-progress (domain-telescope (fixed h) j) e)

-- Domain schemes stop at their DECLARED argument prefix. Their returned
-- type code may itself be a Pi; failure therefore makes no claim about raw
-- exposure inside that result. Every successful head-prefix step is exact.
exposure-success : (s t : Scheme) → exposure-code s ≡ just t
  → Identity.expose (subject {n} s) ≡ just (subject t)
exposure-success s t p = subst (Progress (subject s) subject) p (scheme-progress s)

-- Applying one exposed binder is the original beta rule on the fixed
-- annotated telescope; no additional reduction rule is introduced.
exposed-beta : {rs : Ranks k} (A : Native.Term n) (a : Nat)
  (ts : Telescope (suc n) rs r) (e : Fin (suc k)) (x : Native.Term n)
  → Raw.Steps (Raw.app (exposed (bind {a = a} A ts) (fsuc e)) x)
      (Raw.substitute (exposed ts e) x)
exposed-beta A a ts e x = Raw.next Raw.beta Raw.done

replace-telescope : ∀ {m n k r} {rs : Ranks k} → (Fin m → Native.Term n)
  → Telescope m rs r → Telescope n rs r
replace-telescope σ (end T) = end (Raw.replace σ T)
replace-telescope σ (bind A ts) = bind (Raw.replace σ A) (replace-telescope (Raw.liftSubstitution σ) ts)

term-replace : ∀ {m n k r} {rs : Ranks k} (σ : Fin m → Native.Term n) (ts : Telescope m rs r)
  → term (replace-telescope σ ts) ≡ Raw.replace σ (term ts)
term-replace σ (end T) = refl
term-replace σ (bind A ts) = cong (Raw.pi (Raw.replace σ A))
  (term-replace (Raw.liftSubstitution σ) ts)

exposed-replace : ∀ {m n k r} {rs : Ranks k} (σ : Fin m → Native.Term n)
  (ts : Telescope m rs r) (e : Fin (suc k))
  → exposed (replace-telescope σ ts) e ≡ Raw.replace σ (exposed ts e)
exposed-replace σ (end T) e = refl
exposed-replace {rs = a ∷ rs} σ (bind A ts) e = Algebra.fin-cases
  (λ e → exposed (replace-telescope σ (bind {a = a} A ts)) e
    ≡ Raw.replace σ (exposed (bind {a = a} A ts) e)) e
  (cong (Raw.pi (Raw.replace σ A)) (term-replace (Raw.liftSubstitution σ) ts))
  (λ q → cong (Raw.lam (Raw.replace σ A)) (exposed-replace (Raw.liftSubstitution σ) ts q))

replace-cut : ∀ {m n k r} {rs : Ranks k} (σ : Fin m → Native.Term n)
  (ts : Telescope m rs r) (j : Fin (suc k)) (d : Nat)
  → replace-telescope σ (cut ts j d) ≡ cut (replace-telescope σ ts) j d
replace-cut σ (end {r = r} T) j d = Algebra.fin-cases
  (λ j → replace-telescope σ (cut (end {r = r} T) j d)
    ≡ cut (replace-telescope σ (end {r = r} T)) j d) j refl (λ ())
replace-cut {rs = a ∷ rs} σ (bind A ts) j d = Algebra.fin-cases
  (λ j → replace-telescope σ (cut (bind {a = a} A ts) j d)
    ≡ cut (replace-telescope σ (bind {a = a} A ts)) j d) j refl
  (λ q → cong (bind (Raw.replace σ A)) (replace-cut (Raw.liftSubstitution σ) ts q d))

replace-domain : ∀ {m n k r} {rs : Ranks k} (σ : Fin m → Native.Term n)
  (ts : Telescope m rs r) (j : Fin k)
  → replace-telescope σ (domain-telescope ts j) ≡ domain-telescope (replace-telescope σ ts) j
replace-domain σ (end T) ()
replace-domain {rs = a ∷ rs} σ (bind A ts) j = Algebra.fin-cases
  (λ j → replace-telescope σ (domain-telescope (bind {a = a} A ts) j)
    ≡ domain-telescope (replace-telescope σ (bind {a = a} A ts)) j) j refl
  (λ q → cong (bind (Raw.replace σ A)) (replace-domain (Raw.liftSubstitution σ) ts q))

fixed-replace : ∀ {m n} (σ : Fin m → Native.Term n) (h : Basis.Atom)
  → replace-telescope σ (fixed h) ≡ fixed h
fixed-replace σ (Basis.K a b) = refl
fixed-replace σ (Basis.P a b) = refl
fixed-replace σ (Basis.S a b c) = refl
fixed-replace σ (Basis.I1 a) = refl
fixed-replace σ (Basis.I6 a b) = refl
fixed-replace σ (Basis.I7 a b) = refl
fixed-replace σ (Basis.P3 a b c) = refl

subject-replace : ∀ {m n} (σ : Fin m → Native.Term n) (s : Scheme)
  → subject s ≡ Raw.replace σ (subject s)
subject-replace σ (full h e) = cong (λ ts → exposed ts e) (sym (fixed-replace σ h))
  ∙ exposed-replace σ (fixed h) e
subject-replace σ (sort-tail h k e d) = cong (λ ts → exposed ts e)
  (sym (replace-cut σ (fixed h) k d ∙ cong (λ ts → cut ts k d) (fixed-replace σ h)))
  ∙ exposed-replace σ (cut (fixed h) k d) e
subject-replace σ (domain-prefix h j e) = cong (λ ts → exposed ts e)
  (sym (replace-domain σ (fixed h) j ∙ cong (λ ts → domain-telescope ts j) (fixed-replace σ h)))
  ∙ exposed-replace σ (domain-telescope (fixed h) j) e

subject-rename : ∀ {m n} (ρ : Fin m → Fin n) (s : Scheme)
  → subject s ≡ Raw.rename ρ (subject s)
subject-rename ρ s = subject-replace (λ i → Raw.var (ρ i)) s
  ∙ sym (Algebra.replace-rename ρ Raw.var (subject s))
  ∙ Algebra.replace-id (Raw.rename ρ (subject s))

-- Ordinary argument tuples apply an exposed prefix from left to right.
-- The environment remembers exactly the original free variables and the
-- supplied arguments; it is not a valuation oracle or a normalization table.
run-tuple : ∀ {n} (d : Nat) → Native.Term n → (Fin d → Native.Term n) → Native.Term n
run-tuple zero t xs = t
run-tuple (suc d) t xs = run-tuple d (Raw.app t (xs fzero)) (λ i → xs (fsuc i))

plug : ∀ {m n} → (Fin m → Native.Term n) → Native.Term n → Fin (suc m) → Native.Term n
plug σ x i = Raw.caseFin i x σ

remaining : ∀ {m n k r} {rs : Ranks k} → Telescope m rs r → (e : Fin (suc k))
  → (Fin m → Native.Term n) → (Fin (index e) → Native.Term n) → Native.Term n
remaining (end T) e σ xs = Raw.replace σ T
remaining {rs = a ∷ rs} (bind A ts) e σ = Algebra.fin-cases
  (λ e → (Fin (index e) → Native.Term _) → Native.Term _) e
  (λ xs → Raw.replace σ (Raw.pi A (term ts)))
  (λ q xs → remaining ts q (plug σ (xs fzero)) (λ i → xs (fsuc i)))

private
  run-tuple-steps : ∀ {n} (d : Nat) (xs : Fin d → Native.Term n) {t u : Native.Term n}
    → Raw.Steps t u → Raw.Steps (run-tuple d t xs) (run-tuple d u xs)
  run-tuple-steps zero xs p = p
  run-tuple-steps (suc d) xs p = run-tuple-steps d (λ i → xs (fsuc i)) (Raw.steps-app p Raw.done)

  plug-substitution : ∀ {m n} (σ : Fin m → Native.Term n) (x : Native.Term n)
    (b : Native.Term (suc m))
    → Raw.substitute (Raw.replace (Raw.liftSubstitution σ) b) x ≡ Raw.replace (plug σ x) b
  plug-substitution σ x b = Algebra.replace-compose (Raw.liftSubstitution σ) (Raw.single x) b
    ∙ Algebra.replace-cong _ (plug σ x)
      (λ i → Algebra.fin-cases
        (λ i → Raw.substitute (Raw.liftSubstitution σ i) x ≡ plug σ x i) i
        refl (λ j → Algebra.substitute-shift (σ j) x)) b

tuple-beta : ∀ {m n k r} {rs : Ranks k} (ts : Telescope m rs r) (e : Fin (suc k))
  (σ : Fin m → Native.Term n) (xs : Fin (index e) → Native.Term n)
  → Raw.Steps (run-tuple (index e) (Raw.replace σ (exposed ts e)) xs) (remaining ts e σ xs)
tuple-beta (end {r = r} T) e σ = Algebra.fin-cases
  (λ e → (xs : Fin (index e) → Native.Term _)
    → Raw.Steps (run-tuple (index e) (Raw.replace σ (exposed (end {r = r} T) e)) xs)
      (remaining (end {r = r} T) e σ xs)) e (λ xs → Raw.done) (λ ())
tuple-beta {rs = a ∷ rs} (bind A ts) e σ = Algebra.fin-cases
  (λ e → (xs : Fin (index e) → Native.Term _)
    → Raw.Steps (run-tuple (index e) (Raw.replace σ (exposed (bind {a = a} A ts) e)) xs)
      (remaining (bind {a = a} A ts) e σ xs)) e
  (λ xs → Raw.done)
  (λ q xs → Raw.steps-trans
    (run-tuple-steps (index q) (λ i → xs (fsuc i))
      (subst (Raw.Steps _) (plug-substitution σ (xs fzero) (exposed ts q))
        (Raw.next Raw.beta Raw.done)))
    (tuple-beta ts q (plug σ (xs fzero)) (λ i → xs (fsuc i))))
