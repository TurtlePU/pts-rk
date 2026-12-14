{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchChoice where

-- Finite native Church choices with arbitrary typed branch inhabitants.
-- All rank calculations and retained annotations are explicit.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import NativeTyping as N
import NativeSubstitution as Sub
import NativeAlgebra as Algebra
import NativeLeibniz as L
import NativeCatalogueTelescope as T
import NativeTelescopeFold as F
import BoundedReduction as R
private variable n m k l r : Nat

repeated : Nat → (k : Nat) → St.Ranks k
repeated r zero = St.[]
repeated r (suc k) = r St.∷ repeated r k
branches : (r k : Nat) → N.Term n → T.Telescope n (repeated r k) r
branches r zero X = T.end X
branches r (suc k) X = T.bind X (branches r k (R.shift X))
branches-typed : {Γ : N.Context n} {X : N.Term n} (r k : Nat)
  → N.Typ Γ X (R.U r) → T.Typed Γ (branches r k X)
branches-typed r zero hX = hX
branches-typed r (suc k) hX = hX , branches-typed r k (Sub.weakening hX)

cases : Nat → N.Term n → N.Term n
cases zero X = X
cases (suc k) X = L.arrow X (cases k X)
cases-replace : (σ : Fin m → N.Term n) (k : Nat) (X : N.Term m)
  → R.replace σ (cases k X) ≡ cases k (R.replace σ X)
cases-replace σ zero X = refl
cases-replace σ (suc k) X = L.arrow-replace σ X (cases k X)
  ∙ cong (L.arrow (R.replace σ X)) (cases-replace σ k X)
cases-rename : (ρ : Fin m → Fin n) (k : Nat) (X : N.Term m)
  → R.rename ρ (cases k X) ≡ cases k (R.rename ρ X)
cases-rename ρ zero X = refl
cases-rename ρ (suc k) X = L.arrow-rename ρ X (cases k X)
  ∙ cong (L.arrow (R.rename ρ X)) (cases-rename ρ k X)
branches-cases : (r k : Nat) (X : N.Term n) → T.term (branches r k X) ≡ cases k X
branches-cases r zero X = refl
branches-cases r (suc k) X = cong (R.pi X)
  (branches-cases r k (R.shift X) ∙ sym (cases-rename fsuc k X))

raise : {rs : St.Ranks k} → T.Telescope m rs r → N.Term m → N.Term (F.scope k m)
raise (T.end X) t = t
raise (T.bind A ts) t = raise ts (R.shift t)
raise-typed : {Γ : N.Context m} {rs : St.Ranks k} (ts : T.Telescope m rs r)
  {t X : N.Term m} → N.Typ Γ t X → N.Typ (F.last-context Γ ts) (raise ts t) (raise ts X)
raise-typed (T.end X) h = h
raise-typed (T.bind A ts) h = raise-typed ts (Sub.weakening h)
last-exact : (r k : Nat) (X : N.Term n) → F.last-type (branches r k X) ≡ raise (branches r k X) X
last-exact r zero X = refl
last-exact r (suc k) X = last-exact r k (R.shift X)
argument : (k : Nat) → Fin k → N.Term (F.scope k n)
argument zero ()
argument (suc k) i = R.caseFin i (raise (branches zero k (R.var fzero)) (R.var fzero)) (argument k)
-- The telescope rank is computationally irrelevant to raising.
raise-rank : (r s k : Nat) (X t : N.Term n)
  → raise (branches r k X) t ≡ raise (branches s k X) t
raise-rank r s zero X t = refl
raise-rank r s (suc k) X t = raise-rank r s k (R.shift X) (R.shift t)
raise-domain : (r k : Nat) (X Y t : N.Term n)
  → raise (branches r k X) t ≡ raise (branches r k Y) t
raise-domain r zero X Y t = refl
raise-domain r (suc k) X Y t = raise-domain r k (R.shift X) (R.shift Y) (R.shift t)
argument-typed : (Γ : N.Context n) (r k : Nat) (X : N.Term n) (i : Fin k)
  → N.Typ (F.last-context Γ (branches r k X)) (argument k i) (F.last-type (branches r k X))
argument-typed Γ r zero X ()
argument-typed Γ r (suc k) X i = St.fin-cases
  (λ i → N.Typ (F.last-context Γ (branches r (suc k) X)) (argument (suc k) i) (F.last-type (branches r (suc k) X))) i
  (transport (λ j → N.Typ (F.last-context (N.extend Γ X) (branches r k (R.shift X)))
    ((raise-domain r k (R.shift X) (R.var fzero) (R.var fzero) ∙ raise-rank r zero k (R.var fzero) (R.var fzero)) j)
    (sym (last-exact r k (R.shift X)) j))
    (raise-typed (branches r k (R.shift X)) (N.lookup-var fzero)))
  (argument-typed (N.extend Γ X) r k (R.shift X))

telescope : (r k : Nat) → T.Telescope n (zero St.∷ repeated r k) r
telescope r k = T.bind (R.U r) (branches r k (R.var fzero))
choice : (r k : Nat) → N.Term n
choice r k = R.pi (R.U r) (cases k (R.var fzero))
rank : Nat → Nat → Nat
rank r k = St.product-rank (zero St.∷ repeated r k) r
telescope-type : (r k : Nat) → T.term (telescope {n = n} r k) ≡ choice r k
telescope-type r k = cong (R.pi (R.U r)) (branches-cases r k (R.var fzero))
choice-sorted : (Γ : N.Context n) (r k : Nat) → N.Typ Γ (choice r k) (R.U (rank r k))
choice-sorted Γ r k = subst (λ X → N.Typ Γ X (R.U (rank r k))) (telescope-type r k)
  (T.term-typed (telescope r k) (N.universe r , branches-typed r k (N.lookup-var fzero)))
selector : (r k : Nat) → Fin k → N.Term n
selector r k i = F.close (telescope r k) (argument k i)
selector-typed : (Γ : N.Context n) (r k : Nat) (i : Fin k)
  → N.Typ Γ (selector r k i) (choice r k)
selector-typed Γ r k i = subst (N.Typ Γ (selector r k i)) (telescope-type r k)
  (F.close-typed (telescope r k) (N.universe r , branches-typed r k (N.lookup-var fzero))
    (argument-typed (N.extend Γ (R.U r)) r k (R.var fzero) i))

apply : (k : Nat) → N.Term n → (Fin k → N.Term n) → N.Term n
apply = T.run-tuple
apply-typed : {Γ : N.Context n} {X f : N.Term n} (k : Nat) (xs : Fin k → N.Term n)
  → N.Typ Γ f (cases k X) → ((i : Fin k) → N.Typ Γ (xs i) X)
  → N.Typ Γ (apply k f xs) X
apply-typed zero xs hf hxs = hf
apply-typed (suc k) xs hf hxs = apply-typed k (λ i → xs (fsuc i)) (L.arrow-apply hf (hxs fzero)) (λ i → hxs (fsuc i))
eliminate : (k : Nat) → N.Term n → N.Term n → (Fin k → N.Term n) → N.Term n
eliminate k f X xs = apply k (R.app f X) xs
eliminate-typed : {Γ : N.Context n} {X f : N.Term n} (r k : Nat) (xs : Fin k → N.Term n)
  → N.Typ Γ f (choice r k) → N.Typ Γ X (R.U r)
  → ((i : Fin k) → N.Typ Γ (xs i) X) → N.Typ Γ (eliminate k f X xs) X
eliminate-typed {Γ = Γ} {X} {f} r k xs hf hX hxs = apply-typed k xs
  (subst (N.Typ Γ (R.app f X)) (cases-replace (R.single X) k (R.var fzero)) (N.application hf hX)) hxs

filled-raise : {rs : St.Ranks k} (ts : T.Telescope m rs r)
  (σ : Fin m → N.Term n) (xs : Fin k → N.Term n) (t : N.Term m)
  → R.replace (F.filled ts σ xs) (raise ts t) ≡ R.replace σ t
filled-raise (T.end X) σ xs t = refl
filled-raise (T.bind A ts) σ xs t = filled-raise ts (T.plug σ (xs fzero)) (λ i → xs (fsuc i)) (R.shift t)
  ∙ Algebra.replace-rename fsuc (T.plug σ (xs fzero)) t
filled-argument : (r k : Nat) (X : N.Term m) (σ : Fin m → N.Term n)
  (xs : Fin k → N.Term n) (i : Fin k)
  → R.replace (F.filled (branches r k X) σ xs) (argument k i) ≡ xs i
filled-argument r zero X σ xs ()
filled-argument r (suc k) X σ xs i = St.fin-cases
  (λ i → R.replace (F.filled (branches r (suc k) X) σ xs) (argument (suc k) i) ≡ xs i) i
  (cong (R.replace (F.filled (branches r k (R.shift X)) (T.plug σ (xs fzero)) (λ i → xs (fsuc i))))
    (sym (raise-domain r k (R.shift X) (R.var fzero) (R.var fzero) ∙ raise-rank r zero k (R.var fzero) (R.var fzero)))
    ∙ filled-raise (branches r k (R.shift X)) (T.plug σ (xs fzero)) (λ i → xs (fsuc i)) (R.var fzero))
  (filled-argument r k (R.shift X) (T.plug σ (xs fzero)) (λ i → xs (fsuc i)))
selector-beta : (r k : Nat) (i : Fin k) (X : N.Term n) (xs : Fin k → N.Term n)
  → R.Steps (eliminate k (selector r k i) X xs) (xs i)
selector-beta r k i X xs = subst (λ endpoints → R.Steps (fst endpoints) (snd endpoints))
  (λ j → eliminate k (Algebra.replace-id (selector r k i) j) X xs ,
    filled-argument r k (R.var fzero) (T.plug R.var X) xs i j)
  (F.fold-beta (telescope r k) (argument k i) R.var (λ i → R.caseFin i X xs))

choice-rename : (ρ : Fin m → Fin n) (r k : Nat)
  → R.rename ρ (choice r k) ≡ choice r k
choice-rename ρ r k = cong (R.pi (R.U r)) (cases-rename (R.liftRenaming ρ) k (R.var fzero))
choice-replace : (σ : Fin m → N.Term n) (r k : Nat)
  → R.replace σ (choice r k) ≡ choice r k
choice-replace σ r k = cong (R.pi (R.U r)) (cases-replace (R.liftSubstitution σ) k (R.var fzero))
raise-choice : {rs : St.Ranks k} (ts : T.Telescope m rs r) (q l : Nat)
  → raise ts (choice q l) ≡ choice q l
raise-choice (T.end X) q l = refl
raise-choice (T.bind A ts) q l = cong (raise ts) (choice-rename fsuc q l) ∙ raise-choice ts q l
last-sorted : {Γ : N.Context m} {rs : St.Ranks k} (ts : T.Telescope m rs r)
  → T.Typed Γ ts → N.Typ (F.last-context Γ ts) (F.last-type ts) (R.U r)
last-sorted (T.end X) h = h
last-sorted (T.bind A ts) (h , hs) = last-sorted ts hs

apply-replace : (σ : Fin m → N.Term n) (k : Nat) (f : N.Term m) (xs : Fin k → N.Term m)
  → R.replace σ (apply k f xs) ≡ apply k (R.replace σ f) (λ i → R.replace σ (xs i))
apply-replace σ zero f xs = refl
apply-replace σ (suc k) f xs = apply-replace σ k (R.app f (xs fzero)) (λ i → xs (fsuc i))
apply-cong : (k : Nat) (f g : N.Term n) (xs ys : Fin k → N.Term n)
  → f ≡ g → ((i : Fin k) → xs i ≡ ys i) → apply k f xs ≡ apply k g ys
apply-cong k f g xs ys p q = cong₂ (apply k) p (funExt q)
apply-steps : (k : Nat) (xs : Fin k → N.Term n) {f g : N.Term n}
  → R.Steps f g → R.Steps (apply k f xs) (apply k g xs)
apply-steps zero xs p = p
apply-steps (suc k) xs p = apply-steps k (λ i → xs (fsuc i)) (R.steps-app p R.done)

-- Finite maps fuse with the final branch handler, at the same carrier X.
map-body : (r k l : Nat) → (Fin k → Fin l) → N.Term n → N.Term (F.scope l (suc n))
map-body r k l f c = eliminate k (raise (telescope r l) c)
  (F.last-type (branches r l (R.var fzero))) (λ i → argument l (f i))
map : (r k l : Nat) → (Fin k → Fin l) → N.Term n → N.Term n
map r k l f c = F.close (telescope r l) (map-body r k l f c)
map-typed : {Γ : N.Context n} {c : N.Term n} (r k l : Nat) (f : Fin k → Fin l)
  → N.Typ Γ c (choice r k) → N.Typ Γ (map r k l f c) (choice r l)
map-typed {Γ = Γ} {c} r k l f hc = subst (N.Typ Γ (map r k l f c)) (telescope-type r l)
  (F.close-typed (telescope r l) (N.universe r , branches-typed r l (N.lookup-var fzero))
    (eliminate-typed r k (λ i → argument l (f i))
      (subst (N.Typ (F.last-context Γ (telescope r l)) (raise (telescope r l) c))
        (raise-choice (telescope r l) r k) (raise-typed (telescope r l) hc))
      (last-sorted (branches r l (R.var fzero)) (branches-typed r l (N.lookup-var fzero)))
      (λ i → argument-typed (N.extend Γ (R.U r)) r l (R.var fzero) (f i))))
map-beta : (r k l : Nat) (f : Fin k → Fin l) (c : N.Term m)
  (σ : Fin m → N.Term n) (X : N.Term n) (xs : Fin l → N.Term n)
  → R.Steps (eliminate l (R.replace σ (map r k l f c)) X xs)
      (eliminate k (R.replace σ c) X (λ i → xs (f i)))
map-beta r k l f c σ X xs = subst (R.Steps _) result
  (F.fold-beta (telescope r l) (map-body r k l f c) σ (λ i → R.caseFin i X xs))
  where
  fill = F.filled (telescope r l) σ (λ i → R.caseFin i X xs)
  carrier : R.replace fill (F.last-type (branches r l (R.var fzero))) ≡ X
  carrier = cong (R.replace fill) (last-exact r l (R.var fzero))
    ∙ filled-raise (branches r l (R.var fzero)) (T.plug σ X) xs (R.var fzero)
  result : R.replace fill (map-body r k l f c) ≡ eliminate k (R.replace σ c) X (λ i → xs (f i))
  result = apply-replace fill k (R.app (raise (telescope r l) c) (F.last-type (branches r l (R.var fzero))))
      (λ i → argument l (f i))
    ∙ apply-cong k _ _ _ _ (cong₂ R.app (filled-raise (telescope r l) σ (λ i → R.caseFin i X xs) c) carrier)
      (λ i → filled-argument r l (R.var fzero) (T.plug σ X) xs (f i))
map-beta-id : (r k l : Nat) (f : Fin k → Fin l) (c X : N.Term n) (xs : Fin l → N.Term n)
  → R.Steps (eliminate l (map r k l f c) X xs) (eliminate k c X (λ i → xs (f i)))
map-beta-id r k l f c X xs = subst (λ z → R.Steps (fst z) (snd z))
  (λ i → eliminate l (Algebra.replace-id (map r k l f c) i) X xs ,
    eliminate k (Algebra.replace-id c i) X (λ i → xs (f i)))
  (map-beta r k l f c R.var X xs)

selector-beta-sub : (r k : Nat) (i : Fin k) (σ : Fin m → N.Term n)
  (X : N.Term n) (xs : Fin k → N.Term n)
  → R.Steps (eliminate k (R.replace σ (selector r k i)) X xs) (xs i)
selector-beta-sub r k i σ X xs = subst (R.Steps _)
  (filled-argument r k (R.var fzero) (T.plug σ X) xs i)
  (F.fold-beta (telescope r k) (argument k i) σ (λ i → R.caseFin i X xs))

apply-beta : (k : Nat) (xs : Fin k → N.Term n) {f g : N.Term n}
  → N.Beta f g → N.Beta (apply k f xs) (apply k g xs)
apply-beta zero xs p = p
apply-beta (suc k) xs p = apply-beta k (λ i → xs (fsuc i)) (Algebra.beta-app p N.beta-refl)
