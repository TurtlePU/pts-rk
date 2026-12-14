{-# OPTIONS --cubical --safe --guardedness #-}
module NativeFiniteChoicePrograms where

-- Fixed finite tables over original Church choices.  Extraction below is
-- homogeneous: every table entry inhabits the SAME original type A.  It is
-- actual unquotation into A, not a syntax-code decoder or a heterogeneous
-- dependent eliminator for arbitrary Church choices.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import NativeTyping as N
import NativeSubstitution as Sub
import NativeAlgebra as Algebra
import NativeLeibniz as L
import NativeChurchChoice as C
import NativeCatalogueTelescope as T
import NativeTelescopeFold as F
import BoundedReduction as R
private variable n m k l r : Nat

close-steps : {rs : St.Ranks k} (ts : T.Telescope n rs r)
  {u v : N.Term (F.scope k n)} → R.Steps u v → R.Steps (F.close ts u) (F.close ts v)
close-steps (T.end A) p = p
close-steps (T.bind A ts) p = R.steps-lam R.done (close-steps ts p)

raise-environment : {rs : St.Ranks k} (ts : T.Telescope n rs r)
  → Fin n → N.Term (F.scope k n)
raise-environment ts i = C.raise ts (R.var i)
raise-as-replace : {rs : St.Ranks k} (ts : T.Telescope n rs r) (t : N.Term n)
  → C.raise ts t ≡ R.replace (raise-environment ts) t
raise-as-replace (T.end A) t = sym (Algebra.replace-id t)
raise-as-replace (T.bind A ts) t = raise-as-replace ts (R.shift t)
  ∙ Algebra.replace-rename fsuc (raise-environment ts) t

-- Literal selector output, not merely equality after an arbitrary observer.
unary-selector-beta : (r k l : Nat) (f : Fin k → Fin l) (i : Fin k)
  → R.Steps (C.map {n = n} r k l f (C.selector r k i)) (C.selector r l (f i))
unary-selector-beta r k l f i = close-steps (C.telescope r l)
  (subst (λ c → R.Steps
      (C.eliminate k c (F.last-type (C.branches r l (R.var fzero)))
        (λ j → C.argument l (f j))) (C.argument l (f i)))
    (sym (raise-as-replace (C.telescope r l) (C.selector r k i)))
    (C.selector-beta-sub r k i (raise-environment (C.telescope r l))
      (F.last-type (C.branches r l (R.var fzero))) (λ j → C.argument l (f j))))

-- A finite homogeneous table, open in the actual native context if needed.
extract : (r k : Nat) → N.Term n → (Fin k → N.Term n) → N.Term n → N.Term n
extract r k A values c = C.eliminate k c A values
extract-typed : {Γ : N.Context n} {A c : N.Term n} (r k : Nat) (values : Fin k → N.Term n)
  → N.Typ Γ A (R.U r) → ((i : Fin k) → N.Typ Γ (values i) A)
  → N.Typ Γ c (C.choice r k) → N.Typ Γ (extract r k A values c) A
extract-typed r k values hA hs hc = C.eliminate-typed r k values hc hA hs
extract-selector-beta : (r k : Nat) (A : N.Term n) (values : Fin k → N.Term n) (i : Fin k)
  → R.Steps (extract r k A values (C.selector r k i)) (values i)
extract-selector-beta r k A values i = C.selector-beta r k i A values

extract-program : (r k : Nat) → N.Term n → (Fin k → N.Term n) → N.Term n
extract-program r k A values = R.lam (C.choice r k)
  (extract r k (R.shift A) (λ i → R.shift (values i)) (R.var fzero))
extract-program-typed : {Γ : N.Context n} {A : N.Term n} (r k : Nat) (values : Fin k → N.Term n)
  → N.Typ Γ A (R.U r) → ((i : Fin k) → N.Typ Γ (values i) A)
  → N.Typ Γ (extract-program r k A values) (L.arrow (C.choice r k) A)
extract-program-typed {Γ = Γ} {A} r k values hA hs = N.abstraction (C.choice-sorted Γ r k)
  (extract-typed r k (λ i → R.shift (values i)) (Sub.weakening hA)
    (λ i → Sub.weakening (hs i))
    (subst (N.Typ (N.extend Γ (C.choice r k)) (R.var fzero))
      (C.choice-rename fsuc r k) (N.lookup-var fzero)))
extract-program-rank : Nat → Nat → Nat
extract-program-rank r k = max (suc (C.rank r k)) r
extract-program-sorted : {Γ : N.Context n} {A : N.Term n} (r k : Nat)
  → N.Typ Γ A (R.U r)
  → N.Typ Γ (L.arrow (C.choice r k) A) (R.U (extract-program-rank r k))
extract-program-sorted {Γ = Γ} r k hA = L.arrow-sorted (C.choice-sorted Γ r k) hA

extract-replace : (σ : Fin m → N.Term n) (r k : Nat) (A c : N.Term m)
  (values : Fin k → N.Term m)
  → R.replace σ (extract r k A values c)
    ≡ extract r k (R.replace σ A) (λ i → R.replace σ (values i)) (R.replace σ c)
extract-replace σ r k A c values = C.apply-replace σ k (R.app c A) values
extract-program-beta : (r k : Nat) (A c : N.Term n) (values : Fin k → N.Term n)
  → R.Steps (R.app (extract-program r k A values) c) (extract r k A values c)
extract-program-beta r k A c values = subst (R.Steps _)
  (extract-replace (R.single c) r k (R.shift A) (R.var fzero) (λ i → R.shift (values i))
   ∙ C.apply-cong k _ _ _ _ (cong (R.app c) (Algebra.substitute-shift A c))
     (λ i → Algebra.substitute-shift (values i) c))
  (R.next R.beta R.done)
extract-program-selector : (r k : Nat) (A : N.Term n) (values : Fin k → N.Term n) (i : Fin k)
  → R.Steps (R.app (extract-program r k A values) (C.selector r k i)) (values i)
extract-program-selector r k A values i = R.steps-trans
  (extract-program-beta r k A (C.selector r k i) values)
  (extract-selector-beta r k A values i)

-- Inclusion/map compatibility of extraction. The choice itself may be any
-- native term; no selector/no-junk hypothesis appears in this equation.
extract-map-beta : (r k l : Nat) (f : Fin k → Fin l) (A c : N.Term n)
  (values : Fin l → N.Term n)
  → R.Steps (extract r l A values (C.map r k l f c))
      (extract r k A (λ i → values (f i)) c)
extract-map-beta r k l f A c values = C.map-beta-id r k l f c A values
