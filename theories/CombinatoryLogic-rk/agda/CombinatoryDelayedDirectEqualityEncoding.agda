{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedDirectEqualityEncoding where

-- Actual typed equation certificates in the full finite Church interface.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (~_)
open import Cubical.Data.Unit using (Unit; tt)
open import FiniteSyntax using (Fin; fzero; fsuc)
import CombinatoryDelayedSyntax as S
import CombinatoryDelayedExpansion as X
open import CombinatoryDelayedDirectCertificates using (Good; Form; Has; Sub; ContextEq; TypeEq; TermEq; SubEq)
import CombinatoryDelayedDirectEncoding as Encode
import CombinatoryDelayedDirectCertificates as C
import CombinatoryDelayedContextView as View
import CombinatoryRankedExpansionContexts as Context
import CombinatoryRankedExpansionContextLaws as ContextLaws
import CombinatoryDelayedRepresentationRules as Rep
import CombinatoryDelayedRepresentationProofs as RP
import CombinatoryDelayedLawRules as Law
import CombinatoryDelayedFormationRules as Rule
import CombinatoryIntrinsicRuleProofs as IP
import CombinatoryIntrinsicCertificates as Old
import CombinatoryExpansionTyping as E
import BoundedReduction as Raw
import CombinatoryExpansionRuleProofs as EP
import CombinatoryDataTree as D
import ChurchRuleSyntax as R
import ChurchRuleExtension as Extension
open import CombinatoryImageRules using (Tuple; []; _∷_; lookup; one; two)
private variable n m : Nat

context-equal : D.Tree → D.Tree → D.Tree
context-equal Γ Δ = D.tag 44 (D.field2 Γ Δ)
type-equal : D.Tree → D.Tree → D.Tree → D.Tree → D.Tree → D.Tree
type-equal Γ a A b B = D.tag 45 (D.field3 Γ (D.field2 a A) (D.field2 b B))
term-equal : D.Tree → D.Tree → D.Tree → D.Tree → D.Tree → D.Tree → D.Tree → D.Tree
term-equal Γ t a A u b B = D.tag 46 (D.field3 Γ (D.field3 t a A) (D.field3 u b B))
sub-equal : D.Tree → D.Tree → D.Tree → D.Tree → D.Tree
sub-equal Γ Δ σ τ = D.tag 47 (D.field4 Γ Δ σ τ)

representation-index : Fin 191 → Fin 243
representation-index i = Extension.include 7 (Extension.include 45 i)
representation-agrees : (i : Fin 191) → Rule.rules (representation-index i) ≡ Rep.rules i
representation-agrees i = Extension.agrees Law.schemas Rule.new-schemas (Extension.include 45 i)
  ∙ Extension.agrees Rep.schemas Law.new-schemas i
invoke : (i : Fin 191) (schema : R.Rule) → Rep.rules i ≡ schema → Extension.Action Rule.rules schema
invoke i schema p = Extension.invoke Rule.rules (representation-index i) schema (representation-agrees i ∙ p)

equal : {t u : E.Shape n} → E.Equal t u → R.Derivation Rule.rules (EP.equal (EP.term t) (EP.term u))
equal p = Encode.lift-representation (RP.lift (IP.lift-proof (EP.equal-proof p)))

type : {Γ : S.Context n} {a b : Nat} {A B : S.Type n} → TypeEq Γ a A b B
  → R.Derivation Rule.rules (type-equal (S.context Γ) (D.number a) (S.type A) (D.number b) (S.type B))
type {Γ = Γ} {a} {b} {A} {B} p = invoke Rep.type-reflection-index Rep.type-reflection-schema refl
  (lookup (S.context Γ ∷ D.number a ∷ S.type A ∷ D.number b ∷ S.type B ∷ EP.term (X.type A) ∷ EP.term (X.type B) ∷ []))
  (IP.cons-proof (Encode.type (TypeEq.left p)) (IP.cons-proof (Encode.type (TypeEq.right p))
    (IP.cons-proof (Encode.lift-representation (RP.type A))
      (IP.cons-proof (Encode.lift-representation (RP.type B)) (one (equal (TypeEq.equal p)))))))

term : {Γ : S.Context n} {a b : Nat} {A B : S.Type n} {t u : S.Term n} → TermEq Γ t a A u b B
  → R.Derivation Rule.rules (term-equal (S.context Γ) (S.term t) (D.number a) (S.type A)
      (S.term u) (D.number b) (S.type B))
term {Γ = Γ} {a} {b} {A} {B} {t} {u} p = invoke Rep.term-reflection-index Rep.term-reflection-schema refl
  (lookup (S.context Γ ∷ S.term t ∷ D.number a ∷ S.type A ∷ S.term u ∷ D.number b ∷ S.type B
    ∷ EP.term (X.term t) ∷ EP.term (X.term u) ∷ []))
  (IP.cons-proof (Encode.term (TermEq.left p)) (IP.cons-proof (Encode.term (TermEq.right p))
    (IP.cons-proof (Encode.lift-representation (RP.term t))
      (IP.cons-proof (Encode.lift-representation (RP.term u)) (one (equal (TermEq.equal p)))))))

private
  ImageData : Nat → Nat → Set
  ImageData n zero = Unit
  ImageData n (suc m) = Σ (E.Shape n) (λ _ → E.Images n m)
  image-data : (σ : E.Images n m) → ImageData n m
  image-data E.nil = tt
  image-data (E.cons t σ) = t , σ
  from-data : {n m : Nat} → ImageData n m → E.Images n m
  from-data {m = zero} d = E.nil
  from-data {m = suc m} d = E.cons (fst d) (snd d)
  image-exact : (σ : E.Images n m) → from-data (image-data σ) ≡ σ
  image-exact E.nil = refl
  image-exact (E.cons t σ) = refl

images : (σ τ : E.Images n m) → ((i : Fin m) → E.Equal (E.at σ i) (E.at τ i))
  → R.Derivation Rule.rules (RP.equal-images (EP.images σ) (EP.images τ))
images E.nil τ p = subst (λ υ → R.Derivation Rule.rules (RP.equal-images D.leaf (EP.images υ)))
  (image-exact τ) (invoke Rep.images-empty-index Rep.images-empty-schema refl (λ ()) (λ ()))
images (E.cons t σ) τ p =
  let tuple = image-data τ
      u = fst tuple
      υ = snd tuple
      exact = image-exact τ
      equalities = transport (λ j → (i : Fin _) → E.Equal (E.at (E.cons t σ) i) (E.at (exact (~ j)) i)) p
      result = invoke Rep.images-cons-index Rep.images-cons-schema refl
        (lookup (EP.term t ∷ EP.images σ ∷ EP.term u ∷ EP.images υ ∷ []))
        (two (equal (equalities fzero)) (images σ υ (λ i → equalities (fsuc i))))
  in subst (λ υ → R.Derivation Rule.rules (RP.equal-images (EP.images (E.cons t σ)) (EP.images υ))) exact result

substitution : {Γ : S.Context n} {Δ : S.Context m} {σ τ : S.Substitution n m} → SubEq Γ Δ σ τ
  → R.Derivation Rule.rules (sub-equal (S.context Γ) (S.context Δ) (S.substitution σ) (S.substitution τ))
substitution {Γ = Γ} {Δ} {σ} {τ} p = invoke Rep.sub-reflection-index Rep.sub-reflection-schema refl
  (lookup (S.context Γ ∷ S.context Δ ∷ S.substitution σ ∷ S.substitution τ
    ∷ EP.images (X.substitution σ) ∷ EP.images (X.substitution τ) ∷ []))
  (IP.cons-proof (Encode.sub (SubEq.left p)) (IP.cons-proof (Encode.sub (SubEq.right p))
    (IP.cons-proof (Encode.lift-representation (RP.substitution σ))
      (IP.cons-proof (Encode.lift-representation (RP.substitution τ))
        (one (images (X.substitution σ) (X.substitution τ) (SubEq.equal p)))))))

context-reflexivity : (Γ : S.Context n) → Good Γ
  → R.Derivation Rule.rules (context-equal (S.context Γ) (S.context Γ))
context-reflexivity Γ g = Extension.invoke Rule.rules (Extension.include 7 Law.context-reflexivity-index)
  Law.context-reflexivity-schema (Extension.agrees Law.schemas Rule.new-schemas Law.context-reflexivity-index)
  (lookup (S.context Γ ∷ [])) (one (Encode.good Γ g))
context-symmetry : {Γ Δ : D.Tree}
  → R.Derivation Rule.rules (context-equal Γ Δ) → R.Derivation Rule.rules (context-equal Δ Γ)
context-symmetry {Γ} {Δ} e = invoke Rep.context-symmetry-index Rep.context-symmetry-schema refl
  (lookup (Γ ∷ Δ ∷ [])) (one e)
context-transitivity : {Γ Δ Θ : D.Tree}
  → R.Derivation Rule.rules (context-equal Γ Δ) → R.Derivation Rule.rules (context-equal Δ Θ)
  → R.Derivation Rule.rules (context-equal Γ Θ)
context-transitivity {Γ} {Δ} {Θ} e f = invoke Rep.context-transitivity-index Rep.context-transitivity-schema refl
  (lookup (Γ ∷ Δ ∷ Θ ∷ [])) (two e f)

unfold : (Γ : S.Context n) → Good Γ
  → R.Derivation Rule.rules (context-equal (S.context Γ) (S.context (View.canonical (View.view Γ))))
unfold (S.Context.base Old.empty) g = context-reflexivity S.empty-context g
unfold (S.Context.base (Old.extend Γ r A)) g =
  let parts = Context.view-good g
      p : Form (S.Context.base Γ) r (S.Type.base A)
      p = C.form (fst parts) (snd parts)
  in Rule.run-context-unfold (lookup (IP.context Γ ∷ D.number r ∷ D.annotated A ∷ [])) (one (Encode.type p))
unfold (S.Context.extend Γ r A) g = context-reflexivity (S.Context.extend Γ r A) g

context : {Γ Δ : S.Context n} → ContextEq Γ Δ
  → R.Derivation Rule.rules (context-equal (S.context Γ) (S.context Δ))
context {zero} {Γ} {Δ} e = context-transitivity (unfold Γ (Context.left e))
  (context-symmetry (unfold Δ (Context.right e)))
context {suc n} {Γ} {Δ} e =
  let aligned = transport (λ i → Context.Equal (View.meaning Γ (~ i)) (View.meaning Δ (~ i))) e
      parts = ContextLaws.related aligned
      ranks = fst parts
      previous = ContextLaws.equal (C.context (View.parent Γ)) (C.context (View.parent Δ)) (fst (snd parts))
      p : Form (View.parent Γ) (View.rank Γ) (View.type Γ)
      p = C.form (Context.left previous) (fst (snd (snd parts)))
      q : Form (View.parent Δ) (View.rank Γ) (View.type Δ)
      q = C.form (Context.right previous)
        (subst (λ r → E.Typing (C.under (View.parent Δ)) (X.type (View.type Δ)) (Raw.U r))
          (sym ranks) (fst (snd (snd (snd parts)))))
      eq = snd (snd (snd (snd parts)))
      step = invoke Rep.context-extend-equal-index Rep.context-extend-equal-schema refl
        (lookup (S.context (View.parent Γ) ∷ S.context (View.parent Δ) ∷ D.number (View.rank Γ)
          ∷ S.type (View.type Γ) ∷ S.type (View.type Δ) ∷ EP.term (X.type (View.type Γ)) ∷ EP.term (X.type (View.type Δ)) ∷ []))
        (IP.cons-proof (context previous) (IP.cons-proof (Encode.type p) (IP.cons-proof (Encode.type q)
          (IP.cons-proof (Encode.lift-representation (RP.type (View.type Γ)))
            (IP.cons-proof (Encode.lift-representation (RP.type (View.type Δ))) (one (equal eq)))))))
      adjusted = subst (λ r → R.Derivation Rule.rules (context-equal
        (S.context (View.canonical (View.view Γ))) (S.context (S.Context.extend (View.parent Δ) r (View.type Δ))))) ranks step
  in context-transitivity (unfold Γ (Context.left e))
    (context-transitivity adjusted (context-symmetry (unfold Δ (Context.right e))))
