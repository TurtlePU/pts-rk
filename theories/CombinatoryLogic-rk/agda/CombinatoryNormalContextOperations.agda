{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalContextOperations where

-- Context conversion changes certificates only. All program projections stay
-- literal, including under a binder; reconstruction removes proof histories.
open import PTSPrelude
import CombinatoryAnnotatedBracket as C
import CombinatoryNormalAlgebra as N
import CombinatoryNormalCertificates as Cert
import CombinatoryNormalContexts as Context
import CombinatoryMetadataTyping as Meta
import BoundedReduction as Raw
import NativeTyping as Native
import NativeInversion as Inversion
private variable n a b r : Nat
open Context using (Context; Ty; Tm; native; scope; extension; valid)

type-along : {Γ Γ′ : Native.Context n} {Δ : C.Context n}
  → Γ ≡ Γ′ → N.Type Γ Δ r → N.Type Γ′ Δ r
type-along {r = r} p A = N.normal-type (N.Type.code A)
  (N.type-evidence canon (subst (λ Γ → Meta.Proper Γ canon) p (N.TypeEvidence.proper e))
    (subst (λ Γ → Native.Typ Γ (Meta.read canon) (Raw.U r)) p (N.TypeEvidence.sorted e)))
  where
  e = N.Type.evidence A
  canon = N.TypeEvidence.canonical e

term-along : {Γ Γ′ : Native.Context n} {Δ : C.Context n} {A : N.Type Γ Δ r}
  (p : Γ ≡ Γ′) → N.Term A → N.Term (type-along p A)
term-along {A = A} p t = N.normal-term (N.Term.code t)
  (N.term-evidence canon (subst (λ Γ → Meta.Proper Γ canon) p (N.TermEvidence.proper e))
    (subst (λ Γ → Native.Typ Γ (Meta.read canon) (N.read-type A)) p (N.TermEvidence.typed e)))
  where
  e = N.Term.evidence t
  canon = N.TermEvidence.canonical e

type-at : (Γ : Context n) (A : Ty Γ a) → Ty (extension Γ A) b
  → N.Type (N.native-extension A) (N.code-extension A) b
type-at Γ A B = type-along (Context.extension-native Γ A) B

term-at : (Γ : Context n) (A : Ty Γ a) {B : Ty (extension Γ A) b}
  → Tm (extension Γ A) B → N.Term (type-at Γ A B)
term-at Γ A {B} t = term-along {A = B} (Context.extension-native Γ A) t

universe : (Γ : Context n) → Nat → Ty Γ zero
universe Γ i = Cert.repack-type (valid Γ) (N.universe i)

product : (Γ : Context n) (A : Ty Γ a) → Ty (extension Γ A) b → Ty Γ (max (suc a) b)
product Γ A B = Cert.repack-type (valid Γ) (N.product A (type-at Γ A B))

function : (Γ : Context n) (A : Ty Γ a) {B : Ty (extension Γ A) b}
  → Tm (extension Γ A) B → Tm Γ (product Γ A B)
function Γ A {B} t = Cert.repack-term {A = N.product A (type-at Γ A B)} (valid Γ)
  (N.function A {B = type-at Γ A B} (term-at Γ A {B = B} t))

weaken-type : (Γ : Context n) (D : Ty Γ a) → Ty Γ r → Ty (extension Γ D) r
weaken-type Γ D A = Cert.repack-type (valid (extension Γ D))
  (type-along (sym (Context.extension-native Γ D)) (N.weaken-type D A))

weaken-term : (Γ : Context n) (D : Ty Γ a) {A : Ty Γ r}
  → Tm Γ A → Tm (extension Γ D) (weaken-type Γ D A)
weaken-term Γ D {A} t = Cert.repack-term
  {A = type-along (sym (Context.extension-native Γ D)) (N.weaken-type D A)} (valid (extension Γ D))
  (term-along (sym (Context.extension-native Γ D)) (N.weaken-term D {A = A} t))

newest : (Γ : Context n) (A : Ty Γ a)
  → Tm (extension Γ A) (weaken-type Γ A A)
newest Γ A = Cert.repack-term
  {A = type-along (sym (Context.extension-native Γ A)) (N.weaken-type A A)} (valid (extension Γ A))
  (term-along (sym (Context.extension-native Γ A)) (N.newest A))

instantiate : (Γ : Context n) (A : Ty Γ a) → Ty (extension Γ A) b → Tm Γ A → Ty Γ b
instantiate Γ A B x = Cert.repack-type (valid Γ) (N.instantiate (valid Γ) A (type-at Γ A B) x)

application : (Γ : Context n) (A : Ty Γ a) (B : Ty (extension Γ A) b)
  → Tm Γ (product Γ A B) → (x : Tm Γ A) → Tm Γ (instantiate Γ A B x)
application Γ A B f x = Cert.repack-term
  {A = N.instantiate (valid Γ) A (type-at Γ A B) x} (valid Γ) (N.application (valid Γ) A (type-at Γ A B) old-f x)
  where
  old-f = N.convert (N.product A (type-at Γ A B))
    (Inversion.beta-path (sym (Cert.type-read (valid Γ) (N.product A (type-at Γ A B))))) f

as-term : (Γ : Context n) (A : Ty Γ r) → Tm Γ (universe Γ r)
as-term {r = r} Γ A = Cert.repack-term {A = N.universe r} (valid Γ) (N.as-term A)

as-type : (Γ : Context n) (r : Nat) → Tm Γ (universe Γ r) → Ty Γ r
as-type Γ r t = Cert.repack-type (valid Γ) (N.as-type r
  (N.convert (N.universe r) (Inversion.beta-path (sym (Cert.type-read (valid Γ) (N.universe r)))) t))
