{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatorySpineEquivalence where

-- The previous inductive certificate and the arity-recursive tuple contain
-- the same successive typed applications. Both translations preserve run.
open import PTSPrelude
import StrongCombinatory as C
import CombinatoryTransport as Transport
open import Cubical.Data.Unit.Base using (tt)

mutual
  data Inductive {Γ : C.Con} (h : C.Tm Γ) : Nat → Set
  run : ∀ {Γ n} {h : C.Tm Γ} → Inductive h n → C.Tm Γ
  data Inductive {Γ} h where
    done : Inductive h zero
    step : ∀ {n} (sp : Inductive h n) (x : C.Tm Γ)
      → C.Ap (run sp) x → Inductive h (suc n)
  run {h = h} done = h
  run (step sp x d) = C.runAp d

mutual
  encode : ∀ {Γ n} {h : C.Tm Γ} → Inductive h n → C.Spine h n
  encode-run : ∀ {Γ n} {h : C.Tm Γ} (sp : Inductive h n) → C.run (encode sp) ≡ run sp
  encode done = C.done
  encode (step sp x d) = C.step (encode sp) x (Transport.retargetAp d (sym (encode-run sp)) refl)
  encode-run done = refl
  encode-run (step sp x d) = Transport.runAp-cong
    (Transport.retargetAp d (sym (encode-run sp)) refl) d (encode-run sp) refl refl

mutual
  decode : ∀ {Γ n} {h : C.Tm Γ} → C.Spine h n → Inductive h n
  decode-run : ∀ {Γ n} {h : C.Tm Γ} (sp : C.Spine h n) → run (decode sp) ≡ C.run sp
  decode {n = zero} sp = done
  decode {n = suc n} tuple =
    let sp = fst (C.spineData tuple)
        x = fst (snd (C.spineData tuple))
        d = snd (snd (C.spineData tuple))
    in step (decode {n = n} sp) x (Transport.retargetAp d (sym (decode-run {n = n} sp)) refl)
  decode-run {n = zero} sp = refl
  decode-run {n = suc n} tuple =
    let sp = fst (C.spineData tuple)
        d = snd (snd (C.spineData tuple))
    in Transport.runAp-cong
      (Transport.retargetAp d (sym (decode-run {n = n} sp)) refl) d (decode-run {n = n} sp) refl refl

encode-decode-run : ∀ {Γ n} {h : C.Tm Γ} (sp : C.Spine h n)
  → C.run (encode (decode sp)) ≡ C.run sp
encode-decode-run sp = encode-run (decode sp) ∙ decode-run sp

decode-encode-run : ∀ {Γ n} {h : C.Tm Γ} (sp : Inductive h n)
  → run (decode (encode sp)) ≡ run sp
decode-encode-run sp = decode-run (encode sp) ∙ encode-run sp

-- Fixed saturation exposes its last application by computation, including
-- arbitrary tuple certificates rather than only constructed examples.
run-two : ∀ {Γ} {h : C.Tm Γ} (sp : C.Spine h 2)
  → C.run sp ≡ C.runAp (snd (snd (C.spineData sp)))
run-two sp = refl

-- The certificate conversions are inverse, not just equal after evaluation.
tuple-step-path : ∀ {Γ n} {h : C.Tm Γ} {s t : C.Spine h n} {x y : C.Tm Γ}
  {d : C.Ap (C.run s) x} {e : C.Ap (C.run t) y}
  (p : s ≡ t) (q : x ≡ y) → Transport.parameters d ≡ Transport.parameters e
  → C.step s x d ≡ C.step t y e
tuple-step-path {d = d} {e} p q r i = C.step (p i) (q i)
  (Transport.certificate-path d e (cong C.run p) q r i)

inductive-step-path : ∀ {Γ n} {h : C.Tm Γ} {s t : Inductive h n} {x y : C.Tm Γ}
  {d : C.Ap (run s) x} {e : C.Ap (run t) y}
  (p : s ≡ t) (q : x ≡ y) → Transport.parameters d ≡ Transport.parameters e
  → step s x d ≡ step t y e
inductive-step-path {d = d} {e} p q r i = step (p i) (q i)
  (Transport.certificate-path d e (cong run p) q r i)

encode-decode : ∀ {Γ n} {h : C.Tm Γ} (sp : C.Spine h n) → encode (decode sp) ≡ sp
encode-decode {n = zero} (C.packSpine tt) = refl
encode-decode {n = suc n} (C.packSpine (sp , x , d)) =
  tuple-step-path (encode-decode {n = n} sp) refl refl

decode-encode : ∀ {Γ n} {h : C.Tm Γ} (sp : Inductive h n) → decode (encode sp) ≡ sp
decode-encode done = refl
decode-encode (step sp x d) = inductive-step-path (decode-encode sp) refl refl
