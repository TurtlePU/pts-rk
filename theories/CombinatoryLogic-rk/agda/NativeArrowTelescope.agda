{-# OPTIONS --cubical --safe --guardedness #-}
module NativeArrowTelescope where
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import NativeTyping as N
import NativeSubstitution as Sub
import NativeAlgebra as A
import NativeCatalogueTelescope as T
import NativeTelescopeFold as Fold
import NativeChurchRuleMethods as M
import NativeChurchRuleNaturality as Natural
import BoundedReduction as R
private variable n k q : Nat

ranks : (k : Nat) → (Fin k → Nat) → St.Ranks k
ranks zero rs = St.[]
ranks (suc k) rs = rs fzero St.∷ ranks k (λ i → rs (fsuc i))

telescope : {q : Nat} (k : Nat) (rs : Fin k → Nat) (As : Fin k → N.Term n) (Z : N.Term n)
  → T.Telescope n (ranks k rs) q
telescope zero rs As Z = T.end Z
telescope (suc k) rs As Z = T.bind (As fzero)
  (telescope k (λ i → rs (fsuc i)) (λ i → R.shift (As (fsuc i))) (R.shift Z))

typed : {q : Nat} {Γ : N.Context n} (k : Nat) (rs : Fin k → Nat) (As : Fin k → N.Term n) (Z : N.Term n)
  → ((i : Fin k) → N.Typ Γ (As i) (R.U (rs i))) → N.Typ Γ Z (R.U q)
  → T.Typed Γ (telescope {q = q} k rs As Z)
typed zero rs As Z hs hZ = hZ
typed (suc k) rs As Z hs hZ = hs fzero , typed k (λ i → rs (fsuc i))
  (λ i → R.shift (As (fsuc i))) (R.shift Z) (λ i → Sub.weakening (hs (fsuc i))) (Sub.weakening hZ)

exact : {q : Nat} (k : Nat) (rs : Fin k → Nat) (As : Fin k → N.Term n) (Z : N.Term n)
  → T.term (telescope {q = q} k rs As Z) ≡ M.arrows k As Z
exact zero rs As Z = refl
exact (suc k) rs As Z = cong (R.pi (As fzero))
  (exact k (λ i → rs (fsuc i)) (λ i → R.shift (As (fsuc i))) (R.shift Z)
    ∙ sym (Natural.arrows fsuc k (λ i → As (fsuc i)) Z))

raise : (k : Nat) → Fin n → Fin (Fold.scope k n)
raise zero i = i
raise (suc k) i = raise k (fsuc i)
parameter : (k : Nat) → Fin k → Fin (Fold.scope k n)
parameter zero ()
parameter (suc k) i = St.fin-cases (λ _ → Fin (Fold.scope (suc k) _)) i
  (raise k fzero) (parameter k)

weaken : {q : Nat} {Γ : N.Context n} {t A : N.Term n}
  (k : Nat) (rs : Fin k → Nat) (As : Fin k → N.Term n) (Z : N.Term n)
  → N.Typ Γ t A
  → N.Typ (Fold.last-context Γ (telescope {q = q} k rs As Z))
      (R.rename (raise k) t) (R.rename (raise k) A)
weaken {Γ = Γ} {t} {A} zero rs As Z p = subst (λ x → N.Typ Γ (fst x) (snd x))
  (λ i → sym (A.rename-id t) i , sym (A.rename-id A) i) p
weaken {t = t} {A} (suc k) rs As Z p = subst
  (λ x → N.Typ _ (fst x) (snd x))
  (λ i → A.rename-compose fsuc (raise k) t i , A.rename-compose fsuc (raise k) A i)
  (weaken k (λ i → rs (fsuc i)) (λ i → R.shift (As (fsuc i))) (R.shift Z) (Sub.weakening p))

parameter-typed : {q : Nat} {Γ : N.Context n} (k : Nat) (rs : Fin k → Nat)
  (As : Fin k → N.Term n) (Z : N.Term n) (i : Fin k)
  → N.Typ (Fold.last-context Γ (telescope {q = q} k rs As Z))
      (R.var (parameter k i)) (R.rename (raise k) (As i))
parameter-typed zero rs As Z ()
parameter-typed {q = q} {Γ = Γ} (suc k) rs As Z i = St.fin-cases
  (λ i → N.Typ (Fold.last-context Γ (telescope {q = q} (suc k) rs As Z))
    (R.var (parameter (suc k) i)) (R.rename (raise (suc k)) (As i))) i
  (subst (N.Typ _ _) (A.rename-compose fsuc (raise k) (As fzero))
    (weaken k (λ i → rs (fsuc i)) (λ i → R.shift (As (fsuc i))) (R.shift Z) (N.lookup-var fzero)))
  (λ j → subst (N.Typ _ _) (A.rename-compose fsuc (raise k) (As (fsuc j)))
    (parameter-typed k (λ i → rs (fsuc i)) (λ i → R.shift (As (fsuc i))) (R.shift Z) j))

last-exact : {q : Nat} (k : Nat) (rs : Fin k → Nat) (As : Fin k → N.Term n) (Z : N.Term n)
  → Fold.last-type (telescope {q = q} k rs As Z) ≡ R.rename (raise k) Z
last-exact zero rs As Z = sym (A.rename-id Z)
last-exact (suc k) rs As Z = last-exact k (λ i → rs (fsuc i))
  (λ i → R.shift (As (fsuc i))) (R.shift Z) ∙ A.rename-compose fsuc (raise k) Z
