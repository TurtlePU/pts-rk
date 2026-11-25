{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchDelayedInterface where

-- The SAME243 methods provide native formation/operations/equations,
-- certificate elimination and homomorphic recoding. The external fibre
-- quotient has its own respectful dependent eliminator. These contracts
-- are not an equality/no-junk theorem for native Church functions.
open import PTSPrelude
import CombinatoryDataTree as D
import CombinatoryDelayedSyntax as S
import CombinatoryDelayedDirectCertificates as C
import CombinatoryDelayedDirectEncoding as Encode
import CombinatoryDelayedDirectEqualityEncoding as EncodeEq
import CombinatoryRankedExpansionContexts as Context
import CombinatoryDelayedFormationRules as Rules
import CombinatoryDelayedQuotients as Q
import CombinatoryDelayedClassifier as Classifier
import NativeChurchDelayedLaws as Laws
import NativeChurchRespectfulElimination as Respectful
import NativeChurchClassifierProjection as Projection
import NativeChurchTree as Tree
import NativeTyping as N
import NativeConfluence as Confluence
import BoundedReduction as R
private variable n m : Nat

module Native = Laws.With Rules.new-schemas
module Fibres = Classifier.Presentation

-- Scope and exact rank/type indices are explicit in this subinterface.
-- Its inhabitance comes from the independent six-rule certificates.
data Judgment : Set where
  context : S.Context n → Judgment
  type : S.Context n → Nat → S.Type n → Judgment
  term : S.Context n → S.Term n → Nat → S.Type n → Judgment
  substitution : S.Context n → S.Context m → S.Substitution n m → Judgment

fibre : Judgment → Q.Fibre
fibre (context Γ) = Q.contexts
fibre (type Γ r A) = Q.types (S.context Γ)
fibre (term Γ t r A) = Q.terms (S.context Γ)
fibre (substitution Γ Δ σ) = Q.substitutions (S.context Γ) (S.context Δ)
data-fields : (J : Judgment) → Q.Data (fibre J)
data-fields (context Γ) = S.context Γ
data-fields (type Γ r A) = D.number r , S.type A
data-fields (term Γ t r A) = S.term t , D.number r , S.type A
data-fields (substitution Γ Δ σ) = S.substitution σ
index : Judgment → D.Tree
index J = Q.judgment (fibre J) (data-fields J)
Certificate : Judgment → Set
Certificate (context Γ) = C.Good Γ
Certificate (type Γ r A) = C.Form Γ r A
Certificate (term Γ t r A) = C.Has Γ t r A
Certificate (substitution Γ Δ σ) = C.Sub Γ Δ σ

represented : (J : Judgment) → Certificate J → Fibres.Certificate (index J)
represented (context Γ) p = Encode.good Γ p
represented (type Γ r A) p = Encode.type {Γ = Γ} {r = r} {A = A} p
represented (term Γ t r A) p = Encode.term {Γ = Γ} {r = r} {A = A} {t = t} p
represented (substitution Γ Δ σ) p = Encode.sub {Γ = Γ} {Δ = Δ} {σ = σ} p

module Scoped = Native.Elimination.Certificates Judgment index Certificate represented

embed : (J : Judgment) → Certificate J → Fibres.Carrier (fibre J)
embed J p = Fibres.class {fibre J} (data-fields J , represented J p)
embed-history : (J : Judgment) (p q : Certificate J) → embed J p ≡ embed J q
embed-history J p q = Fibres.history (fibre J) (data-fields J) (represented J p) (represented J q)

classifier-computes : {Γ : S.Context n} {r : Nat} {A : S.Type n} {t : S.Term n}
  (p : C.Has Γ t r A)
  → Classifier.classifier (S.context Γ) (embed (term Γ t r A) p)
    ≡ embed (type Γ r A) (C.Has.classifier p)
classifier-computes {Γ = Γ} {r} {A} {t} p = Fibres.history (Q.types (S.context Γ))
  (D.number r , S.type A)
  (snd (Classifier.represented (S.context Γ) ((S.term t , D.number r , S.type A) , Encode.term p)))
  (Encode.type (C.Has.classifier p))

-- The stored classifier is also read by an ACTUAL native program, with a
-- fixed input-rank shift. The certificate index does not invoke inference.
open Projection public using (program; program-typed; program-rank; program-sorted; input-rank)
classifier-beta : (r : Nat) (Γ : D.Tree) (x : Q.Data (Q.terms Γ))
  → N.Beta (R.app (program r) (Tree.encode {n = n} (input-rank r) (Q.judgment (Q.terms Γ) x)))
      (Tree.encode r (D.field2 (fst (Classifier.payload Γ x)) (snd (Classifier.payload Γ x))))
classifier-beta r Γ (t , a , A) = N.beta-trans
  (Confluence.steps-beta (Projection.program-beta r (Tree.encode (input-rank r) (D.tag 42 (D.field4 Γ t a A)))))
  (Projection.quoted-beta 42 r Γ t a A)

-- Both classifier proof operations are actual native constructors. Their
-- fields and premise proofs may be arbitrary well-typed native inhabitants.
module ClassifierMethods (r q : Nat) where
  private module Kernel = Native.Runtime.Kernel r q
  module Formation = Kernel.Selected Rules.classifier-formation-schema Rules.classifier-formation-index refl
  module Equality = Kernel.Selected Rules.classifier-equality-schema Rules.classifier-equality-index refl

-- Scoped equality certificates are compiled in the SAME family. They yield
-- actual quotient paths as well as native equality-certificate programs.
data Equation : Set where
  context-equation : S.Context n → S.Context n → Equation
  type-equation : S.Context n → Nat → S.Type n → Nat → S.Type n → Equation
  term-equation : S.Context n → S.Term n → Nat → S.Type n → S.Term n → Nat → S.Type n → Equation
  sub-equation : S.Context n → S.Context m → S.Substitution n m → S.Substitution n m → Equation

equation-index : Equation → D.Tree
equation-index (context-equation Γ Δ) = Q.equation Q.contexts (S.context Γ) (S.context Δ)
equation-index (type-equation Γ a A b B) = Q.equation (Q.types (S.context Γ))
  (D.number a , S.type A) (D.number b , S.type B)
equation-index (term-equation Γ t a A u b B) = Q.equation (Q.terms (S.context Γ))
  (S.term t , D.number a , S.type A) (S.term u , D.number b , S.type B)
equation-index (sub-equation Γ Δ σ τ) = Q.equation (Q.substitutions (S.context Γ) (S.context Δ))
  (S.substitution σ) (S.substitution τ)
EquationCertificate : Equation → Set
EquationCertificate (context-equation Γ Δ) = C.ContextEq Γ Δ
EquationCertificate (type-equation Γ a A b B) = C.TypeEq Γ a A b B
EquationCertificate (term-equation Γ t a A u b B) = C.TermEq Γ t a A u b B
EquationCertificate (sub-equation Γ Δ σ τ) = C.SubEq Γ Δ σ τ

equation-represented : (e : Equation) → EquationCertificate e → Fibres.Certificate (equation-index e)
equation-represented (context-equation Γ Δ) = EncodeEq.context {Γ = Γ} {Δ = Δ}
equation-represented (type-equation Γ a A b B) = EncodeEq.type {Γ = Γ} {a = a} {b = b} {A = A} {B = B}
equation-represented (term-equation Γ t a A u b B) = EncodeEq.term
  {Γ = Γ} {a = a} {b = b} {A = A} {B = B} {t = t} {u = u}
equation-represented (sub-equation Γ Δ σ τ) = EncodeEq.substitution {Γ = Γ} {Δ = Δ} {σ = σ} {τ = τ}
module Equalities = Native.Elimination.Certificates Equation equation-index EquationCertificate equation-represented

context-equal : {Γ Δ : S.Context n} (e : C.ContextEq Γ Δ)
  → embed (context Γ) (Context.left e) ≡ embed (context Δ) (Context.right e)
context-equal {Γ = Γ} {Δ} e = Fibres.path {Q.contexts}
  (S.context Γ , Encode.good Γ (Context.left e)) (S.context Δ , Encode.good Δ (Context.right e))
  (EncodeEq.context {Γ = Γ} {Δ = Δ} e)
type-equal : {Γ : S.Context n} {a b : Nat} {A B : S.Type n} (e : C.TypeEq Γ a A b B)
  → embed (type Γ a A) (C.TypeEq.left e) ≡ embed (type Γ b B) (C.TypeEq.right e)
type-equal {Γ = Γ} {a} {b} {A} {B} e = Fibres.path {Q.types (S.context Γ)}
  ((D.number a , S.type A) , Encode.type (C.TypeEq.left e))
  ((D.number b , S.type B) , Encode.type (C.TypeEq.right e)) (EncodeEq.type e)
term-equal : {Γ : S.Context n} {a b : Nat} {A B : S.Type n} {t u : S.Term n}
  (e : C.TermEq Γ t a A u b B)
  → embed (term Γ t a A) (C.TermEq.left e) ≡ embed (term Γ u b B) (C.TermEq.right e)
term-equal {Γ = Γ} {a} {b} {A} {B} {t} {u} e = Fibres.path {Q.terms (S.context Γ)}
  ((S.term t , D.number a , S.type A) , Encode.term (C.TermEq.left e))
  ((S.term u , D.number b , S.type B) , Encode.term (C.TermEq.right e)) (EncodeEq.term e)
sub-equal : {Γ : S.Context n} {Δ : S.Context m} {σ τ : S.Substitution n m}
  (e : C.SubEq Γ Δ σ τ)
  → embed (substitution Γ Δ σ) (C.SubEq.left e) ≡ embed (substitution Γ Δ τ) (C.SubEq.right e)
sub-equal {Γ = Γ} {Δ} {σ} {τ} e = Fibres.path {Q.substitutions (S.context Γ) (S.context Δ)}
  (S.substitution σ , Encode.sub (C.SubEq.left e)) (S.substitution τ , Encode.sub (C.SubEq.right e))
  (EncodeEq.substitution e)

-- Target algebras explicitly type ALL point/equation methods. Their native
-- equation-index specification yields ranked equality and dependent transport;
-- certificate folding alone is not asserted to provide this specification.
module Targets (r q : Nat) = Respectful.Table r q Rules.rules
