{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryIntrinsicCertificatesNative where

-- Proof-only agreement with ORIGINAL typing. This module does not define
-- the certificate grammar and is not imported by its computational data.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import BoundedReduction as R
import CombinatoryAnnotatedCode as A
import CombinatoryIntrinsicCertificates as C
import CombinatoryExpansionTyping as E
import CombinatoryExpansionTypingNative as EN
import CombinatoryLiteralReadback as L
import CombinatoryLiteralReadbackProofs as LP
import CombinatoryLiteralHeadProofs as HP
import CombinatoryNativeAnnotations as An
import NativeTyping as N
import NativeSubstitution as Sub
module Code = A.Syntax A.CatalogueAtom
private variable n m : Nat

shape-agrees : (t : L.Shape n) → C.shape t ≡ LP.native t
shape-agrees (L.universe r) = refl
shape-agrees (L.variable-term i) = refl
shape-agrees (L.application f x) = cong₂ R.app (shape-agrees f) (shape-agrees x)
shape-agrees (L.function A t) = cong₂ R.lam (shape-agrees A) (shape-agrees t)
shape-agrees (L.product A B) = cong₂ R.pi (shape-agrees A) (shape-agrees B)

expand-agrees : (t : Code.Code n) → C.expand t ≡ An.expand t
expand-agrees (Code.universe r) = refl
expand-agrees (Code.atom h) = shape-agrees _ ∙ HP.native-head h
expand-agrees (Code.var i) = refl
expand-agrees (Code.application a b D F f x) = cong₂ R.app (expand-agrees f) (expand-agrees x)

opened-agrees : (F : Code.Code n) → C.opened F ≡ An.opened F
opened-agrees F = cong (λ t → R.app (R.shift t) (R.var _)) (expand-agrees F)

context : C.Context n → N.Context n
context Γ = EN.context (C.context Γ)

serialize : {Γ : C.Context n} {t T : E.Shape n}
  → N.Typ (context Γ) t T → E.Typing (C.context Γ) t T
serialize {Γ = Γ} {t} {T} p = subst (λ Δ → E.Typing Δ t T)
  (EN.certificate-retract (C.context Γ)) (EN.serialize p)

retype : {Γ : N.Context n} {t u T U : N.Term n}
  → t ≡ u → T ≡ U → N.Typ Γ t T → N.Typ Γ u U
retype {Γ = Γ} p q h = transport (λ i → N.Typ Γ (p i) (q i)) h

coherent-sound : {Γ : C.Context n} {t : Code.Code n}
  → C.Coherent Γ t → An.Coherent (context Γ) t
coherent-sound (C.universe r) = An.universe r
coherent-sound (C.atom h) = An.atom h
coherent-sound (C.free i) = An.free i
coherent-sound (C.application {D = D} {F} {f} {x} d e p q hD hF hf hx) =
  An.application (coherent-sound d) (coherent-sound e)
    (coherent-sound p) (coherent-sound q)
    (retype (expand-agrees D) refl (EN.sound hD))
    (retype (expand-agrees F) (cong (λ D → R.pi D _) (expand-agrees D)) (EN.sound hF))
    (retype (expand-agrees f) (cong₂ R.pi (expand-agrees D) (opened-agrees F)) (EN.sound hf))
    (retype (expand-agrees x) (expand-agrees D) (EN.sound hx))

coherent-complete : {Γ : C.Context n} {t : Code.Code n}
  → An.Coherent (context Γ) t → C.Coherent Γ t
coherent-complete (An.universe r) = C.universe r
coherent-complete (An.atom h) = C.atom h
coherent-complete (An.free i) = C.free i
coherent-complete (An.application {D = D} {E = F} {f} {x} d e p q hD hF hf hx) =
  C.application (coherent-complete d) (coherent-complete e)
    (coherent-complete p) (coherent-complete q)
    (serialize (retype (sym (expand-agrees D)) refl hD))
    (serialize (retype (sym (expand-agrees F)) (cong (λ D → R.pi D _) (sym (expand-agrees D))) hF))
    (serialize (retype (sym (expand-agrees f))
      (cong₂ R.pi (sym (expand-agrees D)) (sym (opened-agrees F))) hf))
    (serialize (retype (sym (expand-agrees x)) (sym (expand-agrees D)) hx))

data ContextEvidence : C.Context n → Set where
  empty : ContextEvidence C.empty
  extend : {Γ : C.Context n} {r : Nat} {D : Code.Code n}
    → ContextEvidence Γ → An.Coherent (context Γ) D
    → N.Typ (context Γ) (An.expand D) (R.U r)
    → ContextEvidence (C.extend Γ r D)

context-sound : {Γ : C.Context n} → C.Good Γ → ContextEvidence Γ
context-sound C.empty = empty
context-sound (C.extend {D = D} g c p) = extend (context-sound g)
  (coherent-sound c) (retype (expand-agrees D) refl (EN.sound p))

context-complete : {Γ : C.Context n} → ContextEvidence Γ → C.Good Γ
context-complete empty = C.empty
context-complete (extend {D = D} g c p) = C.extend (context-complete g)
  (coherent-complete c) (serialize (retype (sym (expand-agrees D)) refl p))

wellformed : {Γ : C.Context n} → C.Good Γ → N.WellFormed (context Γ)
wellformed C.empty = N.wf-empty
wellformed (C.extend g c p) = N.wf-extend (wellformed g) (EN.sound p)

record TypeEvidence (Γ : C.Context n) (r : Nat) (D : Code.Code n) : Set where
  constructor type-evidence
  field
    good : ContextEvidence Γ
    coherent : An.Coherent (context Γ) D
    sorted : N.Typ (context Γ) (An.expand D) (R.U r)

form-sound : {Γ : C.Context n} {r : Nat} {D : Code.Code n}
  → C.Form Γ r D → TypeEvidence Γ r D
form-sound {D = D} (C.form g c p) = type-evidence (context-sound g)
  (coherent-sound c) (retype (expand-agrees D) refl (EN.sound p))

form-complete : {Γ : C.Context n} {r : Nat} {D : Code.Code n}
  → TypeEvidence Γ r D → C.Form Γ r D
form-complete {D = D} (type-evidence g c p) = C.form (context-complete g)
  (coherent-complete c) (serialize (retype (sym (expand-agrees D)) refl p))

record TermEvidence (Γ : C.Context n) (t : Code.Code n) (r : Nat) (D : Code.Code n) : Set where
  constructor term-evidence
  field
    classifier : TypeEvidence Γ r D
    coherent : An.Coherent (context Γ) t
    typed : N.Typ (context Γ) (An.expand t) (An.expand D)

term-sound : {Γ : C.Context n} {t D : Code.Code n} {r : Nat}
  → C.Has Γ t r D → TermEvidence Γ t r D
term-sound {t = t} {D} (C.has d c p) = term-evidence (form-sound d)
  (coherent-sound c) (retype (expand-agrees t) (expand-agrees D) (EN.sound p))

term-complete : {Γ : C.Context n} {t D : Code.Code n} {r : Nat}
  → TermEvidence Γ t r D → C.Has Γ t r D
term-complete {t = t} {D} (term-evidence d c p) = C.has (form-complete d)
  (coherent-complete c) (serialize (retype (sym (expand-agrees t)) (sym (expand-agrees D)) p))

data ImageEvidence (Γ : C.Context n) : C.Images n m → Set where
  nil : ImageEvidence Γ C.nil
  cons : {t : Code.Code n} {σ : C.Images n m}
    → An.Coherent (context Γ) t → ImageEvidence Γ σ → ImageEvidence Γ (C.cons t σ)

image-sound : {Γ : C.Context n} {σ : C.Images n m}
  → C.CoherentImages Γ σ → ImageEvidence Γ σ
image-sound C.nil = nil
image-sound (C.cons p q) = cons (coherent-sound p) (image-sound q)

image-complete : {Γ : C.Context n} {σ : C.Images n m}
  → ImageEvidence Γ σ → C.CoherentImages Γ σ
image-complete nil = C.nil
image-complete (cons p q) = C.cons (coherent-complete p) (image-complete q)

substitution-sound : {Γ : C.Context n} {Δ : C.Context m} {σ : C.Images n m}
  → C.Sub Γ Δ σ → Sub.TypedSub (context Δ) (context Γ) (E.at (C.images σ))
substitution-sound p = EN.sound-sub (C.Sub.typed p)

private
  images-retract : (σ : E.Images n m) → EN.images (E.at σ) ≡ σ
  images-retract E.nil = refl
  images-retract (E.cons t σ) = cong (E.cons t) (images-retract σ)

record SubstitutionEvidence (Γ : C.Context n) (Δ : C.Context m) (σ : C.Images n m) : Set where
  constructor substitution-evidence
  field
    domain : ContextEvidence Γ
    codomain : ContextEvidence Δ
    coherent : ImageEvidence Γ σ
    typed : Sub.TypedSub (context Δ) (context Γ) (E.at (C.images σ))

sub-sound : {Γ : C.Context n} {Δ : C.Context m} {σ : C.Images n m}
  → C.Sub Γ Δ σ → SubstitutionEvidence Γ Δ σ
sub-sound (C.sub g h c p) = substitution-evidence
  (context-sound g) (context-sound h) (image-sound c) (EN.sound-sub p)

sub-complete : {Γ : C.Context n} {Δ : C.Context m} {σ : C.Images n m}
  → SubstitutionEvidence Γ Δ σ → C.Sub Γ Δ σ
sub-complete {Γ = Γ} {Δ} {σ} (substitution-evidence g h c p) =
  C.sub (context-complete g) (context-complete h) (image-complete c)
    (transport (λ i → E.Substitution
      (EN.certificate-retract (C.context Γ) i)
      (EN.certificate-retract (C.context Δ) i)
      (images-retract (C.images σ) i))
      (EN.serialize-sub (context Δ) (E.at (C.images σ)) p))
