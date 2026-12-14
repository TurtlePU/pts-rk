{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryIntrinsicRuleProofs where

-- Every actual four-sort certificate is compiled into the fixed 128-method
-- grammar. All four annotations, declaration ranks and tuple components are
-- retained in the data indices. No native judgment is a premise of this fold.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import CatalogueStages as St
import BoundedReduction as Raw
import CombinatoryAnnotatedCode as A
import CombinatoryIntrinsicCertificates as C
import CombinatoryExpansionTyping as E
import CombinatoryExpansionRules as Expansion
import CombinatoryExpansionRuleProofs as P
import CombinatoryIntrinsicRules as S
import CombinatoryLiteralReadback as L
import CombinatoryLiteralHeads as Heads
import CombinatoryHeadScope as Scope
import CombinatoryHeadRules as HeadRules
import CombinatoryHeadRuleProofs as HeadProofs
import CombinatoryEqualityRules as Equality
import CombinatoryDataTree as D
import ChurchRuleSyntax as R
import ChurchRuleExtension as Extension
open import CombinatoryImageRules using (Tuple; []; _∷_; lookup; one; two)
module Code = A.Syntax A.CatalogueAtom
private variable n m : Nat

cons-proof : {k : Nat} {P : Fin (suc k) → Set}
  → P Raw.fzero → ((i : Fin k) → P (Raw.fsuc i)) → (i : Fin (suc k)) → P i
cons-proof {P = P} p ps i = St.fin-cases P i p ps

context : C.Context n → D.Tree
context C.empty = D.leaf
context (C.extend Γ r D₀) = D.node (D.field2 (D.number r) (D.annotated D₀)) (context Γ)
images : C.Images n m → D.Tree
images C.nil = D.leaf
images (C.cons t σ) = D.node (D.annotated t) (images σ)

expanded context-expanded images-expanded coherent coherent-images : D.Tree → D.Tree → D.Tree
expanded t T = D.tag 26 (D.field2 t T)
context-expanded g d = D.tag 27 (D.field2 g d)
images-expanded e s = D.tag 28 (D.field2 e s)
coherent g t = D.tag 29 (D.field2 g t)
coherent-images g e = D.tag 33 (D.field2 g e)
good : D.Tree → D.Tree
good g = D.tag 30 (D.field1 g)
form sub : D.Tree → D.Tree → D.Tree → D.Tree
form g r d = D.tag 31 (D.field3 g r d)
sub g d e = D.tag 34 (D.field3 g d e)
has : D.Tree → D.Tree → D.Tree → D.Tree → D.Tree
has g t r d = D.tag 32 (D.field4 g t r d)

lift-proof : {J : D.Tree} → R.Derivation Expansion.rules J → R.Derivation S.rules J
lift-proof = Extension.extend Expansion.schemas S.new-schemas

shape-agrees : (t : L.Shape n) → P.term (C.shape t) ≡ L.shape t
shape-agrees (L.universe r) = refl
shape-agrees (L.variable-term i) = refl
shape-agrees (L.application f x) = cong₂ (λ f x → D.tag 3 (D.field2 f x)) (shape-agrees f) (shape-agrees x)
shape-agrees (L.function A b) = cong₂ (λ A b → D.tag 4 (D.field2 A b)) (shape-agrees A) (shape-agrees b)
shape-agrees (L.product A B) = cong₂ (λ A B → D.tag 5 (D.field2 A B)) (shape-agrees A) (shape-agrees B)

head-proof : (h : A.CatalogueAtom) → R.Derivation S.rules
  (Equality.head-judgment (D.atom h) (P.term (C.shape (Heads.head {n} h))))
head-proof {n = n} h = subst (λ t → R.Derivation S.rules (Equality.head-judgment (D.atom h) t))
  (Scope.head {n = zero} {m = n} h ∙ sym (shape-agrees (Heads.head {n} h)))
  (lift-proof (Extension.extend HeadRules.schemas Expansion.new-schemas (HeadProofs.head h)))

expand-proof : (t : Code.Code n) → R.Derivation S.rules (expanded (D.annotated t) (P.term (C.expand t)))
expand-proof (Code.universe r) = S.run-expand-universe (lookup (D.number r ∷ [])) (λ ())
expand-proof (Code.atom h) = S.run-expand-atom (lookup (D.atom h ∷ P.term (C.expand (Code.atom h)) ∷ [])) (one (head-proof h))
expand-proof (Code.var i) = S.run-expand-free (lookup (D.number (St.index i) ∷ [])) (λ ())
expand-proof (Code.application a b D₀ F f x) = S.run-expand-application
  (lookup (D.number a ∷ D.number b ∷ D.annotated D₀ ∷ D.annotated F ∷ D.annotated f ∷ D.annotated x ∷ P.term (C.expand f) ∷ P.term (C.expand x) ∷ []))
  (two (expand-proof f) (expand-proof x))

context-proof : (Γ : C.Context n) → R.Derivation S.rules (context-expanded (context Γ) (P.context (C.context Γ)))
context-proof C.empty = S.run-context-empty (λ ()) (λ ())
context-proof (C.extend Γ r D₀) = S.run-context-extend
  (lookup (context Γ ∷ D.number r ∷ D.annotated D₀ ∷ P.context (C.context Γ) ∷ P.term (C.expand D₀) ∷ []))
  (two (context-proof Γ) (expand-proof D₀))
images-proof : (σ : C.Images n m) → R.Derivation S.rules (images-expanded (images σ) (P.images (C.images σ)))
images-proof C.nil = S.run-images-empty (λ ()) (λ ())
images-proof (C.cons t σ) = S.run-images-cons
  (lookup (D.annotated t ∷ images σ ∷ P.term (C.expand t) ∷ P.images (C.images σ) ∷ []))
  (two (expand-proof t) (images-proof σ))

coherent-proof : {Γ : C.Context n} {t : Code.Code n}
  → C.Coherent Γ t → R.Derivation S.rules (coherent (P.context (C.context Γ)) (D.annotated t))
coherent-proof {Γ = Γ} (C.universe r) = S.run-coherent-universe (lookup (P.context (C.context Γ) ∷ D.number r ∷ [])) (λ ())
coherent-proof {Γ = Γ} (C.atom h) = S.run-coherent-atom (lookup (P.context (C.context Γ) ∷ D.atom h ∷ [])) (λ ())
coherent-proof {Γ = Γ} (C.free i) = S.run-coherent-free (lookup (P.context (C.context Γ) ∷ D.number (St.index i) ∷ [])) (λ ())
coherent-proof {Γ = Γ} (C.application {a} {b} {D = D₀} {F} {f} {x} d e p q hD hF hf hx) =
  S.run-coherent-application
    (lookup (P.context (C.context Γ) ∷ D.number a ∷ D.number b ∷ D.annotated D₀ ∷ D.annotated F ∷ D.annotated f ∷ D.annotated x
      ∷ P.term (C.expand D₀) ∷ P.term (C.expand F) ∷ P.term (C.expand f) ∷ P.term (C.expand x) ∷ P.term (Raw.shift (C.expand F)) ∷ []))
    (cons-proof (coherent-proof d)
      (cons-proof (coherent-proof e)
      (cons-proof (coherent-proof p)
      (cons-proof (coherent-proof q)
      (cons-proof (expand-proof D₀)
      (cons-proof (expand-proof F)
      (cons-proof (expand-proof f)
      (cons-proof (expand-proof x)
      (cons-proof (lift-proof (P.rename-proof P.shift (C.expand F)))
      (cons-proof (lift-proof (P.typing-proof hD))
      (cons-proof (lift-proof (P.typing-proof hF))
      (cons-proof (lift-proof (P.typing-proof hf))
      (one (lift-proof (P.typing-proof hx)))))))))))))))

good-proof : {Γ : C.Context n} → C.Good Γ → R.Derivation S.rules (good (context Γ))
good-proof C.empty = S.run-good-empty (λ ()) (λ ())
good-proof (C.extend {Γ = Γ} {r} {D = D₀} g c p) = S.run-good-extend
  (lookup (context Γ ∷ D.number r ∷ D.annotated D₀ ∷ P.context (C.context Γ) ∷ P.term (C.expand D₀) ∷ []))
  (cons-proof (good-proof g) (cons-proof (context-proof Γ) (cons-proof (coherent-proof c)
    (cons-proof (expand-proof D₀) (one (lift-proof (P.typing-proof p)))))))

form-proof : {Γ : C.Context n} {r : Nat} {D₀ : Code.Code n}
  → C.Form Γ r D₀ → R.Derivation S.rules (form (context Γ) (D.number r) (D.annotated D₀))
form-proof {Γ = Γ} {r} {D₀} (C.form g c p) = S.run-form
  (lookup (context Γ ∷ D.number r ∷ D.annotated D₀ ∷ P.context (C.context Γ) ∷ P.term (C.expand D₀) ∷ []))
  (cons-proof (good-proof g) (cons-proof (context-proof Γ) (cons-proof (coherent-proof c)
    (cons-proof (expand-proof D₀) (one (lift-proof (P.typing-proof p)))))))

has-proof : {Γ : C.Context n} {r : Nat} {t D₀ : Code.Code n}
  → C.Has Γ t r D₀ → R.Derivation S.rules (has (context Γ) (D.annotated t) (D.number r) (D.annotated D₀))
has-proof {Γ = Γ} {r} {t} {D₀} (C.has d c p) = S.run-has
  (lookup (context Γ ∷ D.annotated t ∷ D.number r ∷ D.annotated D₀ ∷ P.context (C.context Γ) ∷ P.term (C.expand t) ∷ P.term (C.expand D₀) ∷ []))
  (cons-proof (form-proof d) (cons-proof (context-proof Γ) (cons-proof (coherent-proof c)
    (cons-proof (expand-proof t) (cons-proof (expand-proof D₀) (one (lift-proof (P.typing-proof p))))))))

coherent-images-proof : {Γ : C.Context n} {σ : C.Images n m}
  → C.CoherentImages Γ σ → R.Derivation S.rules (coherent-images (P.context (C.context Γ)) (images σ))
coherent-images-proof {Γ = Γ} C.nil = S.run-coherent-images-empty (lookup (P.context (C.context Γ) ∷ [])) (λ ())
coherent-images-proof {Γ = Γ} (C.cons {t = t} {σ} p q) = S.run-coherent-images-cons
  (lookup (P.context (C.context Γ) ∷ D.annotated t ∷ images σ ∷ [])) (two (coherent-proof p) (coherent-images-proof q))

sub-proof : {Γ : C.Context n} {Δ : C.Context m} {σ : C.Images n m}
  → C.Sub Γ Δ σ → R.Derivation S.rules (sub (context Γ) (context Δ) (images σ))
sub-proof {Γ = Γ} {Δ} {σ} (C.sub g h c p) = S.run-sub
  (lookup (context Γ ∷ context Δ ∷ images σ ∷ P.context (C.context Γ) ∷ P.context (C.context Δ) ∷ P.images (C.images σ) ∷ []))
  (cons-proof (good-proof g) (cons-proof (good-proof h) (cons-proof (context-proof Γ)
    (cons-proof (context-proof Δ) (cons-proof (coherent-images-proof c)
    (cons-proof (images-proof σ) (one (lift-proof (P.substitution-proof p)))))))))

-- One finite indexed certificate family, with the four intrinsic sorts.
-- Scope, domain/codomain context, rank and subject/classifier codes are data.
data Judgment : Set where
  con : {n : Nat} → C.Context n → Judgment
  ty : {n : Nat} → C.Context n → Nat → Code.Code n → Judgment
  tm : {n : Nat} → C.Context n → Code.Code n → Nat → Code.Code n → Judgment
  arrow : {n m : Nat} → C.Context n → C.Context m → C.Images n m → Judgment

index : Judgment → D.Tree
index (con Γ) = good (context Γ)
index (ty Γ r A) = form (context Γ) (D.number r) (D.annotated A)
index (tm Γ t r A) = has (context Γ) (D.annotated t) (D.number r) (D.annotated A)
index (arrow Γ Δ σ) = sub (context Γ) (context Δ) (images σ)

Certificate : Judgment → Set
Certificate (con Γ) = C.Good Γ
Certificate (ty Γ r A) = C.Form Γ r A
Certificate (tm Γ t r A) = C.Has Γ t r A
Certificate (arrow Γ Δ σ) = C.Sub Γ Δ σ

represented : (J : Judgment) → Certificate J → R.Derivation S.rules (index J)
represented (con Γ) = good-proof
represented (ty Γ r A) = form-proof
represented (tm Γ t r A) = has-proof
represented (arrow Γ Δ σ) = sub-proof
