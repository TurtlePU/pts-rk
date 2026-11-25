{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalTelescopeSemantics where

-- Proof-side agreement. A single classifier-telescope equality determines
-- all bounded exposure/cut/domain subjects, so finite stages need no new
-- handwritten typing table and no arbitrary native quotation.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Maybe using (Maybe; just; nothing)
import Cubical.Data.Maybe.Properties as Maybe
import CatalogueStages as St
import CombinatoryAnnotatedBracket as C
import CombinatoryNormalAlgebra as N
import CombinatoryNormalValues as V
import CombinatoryNormalTelescopes as T
import NativeCatalogueTelescope as NT
import NativeTyping as Native
import BoundedReduction as Raw
private variable n k r s : Nat

native : {Γ : Native.Context n} {Δ : C.Context n} {rs : St.Ranks k}
  → T.Telescope Γ Δ rs r → NT.Telescope n rs r
native (T.end D) = NT.end (N.read-type D)
native (T.bind D ts) = NT.bind (N.read-type D) (native ts)

typed : {Γ : Native.Context n} {Δ : C.Context n} {rs : St.Ranks k}
  (ts : T.Telescope Γ Δ rs r) → NT.Typed Γ (native ts)
typed (T.end D) = N.TypeEvidence.sorted (N.Type.evidence D)
typed (T.bind D ts) = N.TypeEvidence.sorted (N.Type.evidence D) , typed ts

fold-exact : {Γ : Native.Context n} {Δ : C.Context n} {rs : St.Ranks k}
  (ts : T.Telescope Γ Δ rs r) → N.read-type (T.fold ts) ≡ NT.term (native ts)
fold-exact (T.end D) = refl
fold-exact (T.bind D ts) = cong (Raw.pi (N.read-type D)) (fold-exact ts)

exposed-exact : {Γ : Native.Context n} {Δ : C.Context n} {rs : St.Ranks k}
  (ts : T.Telescope Γ Δ rs r) (e : Fin (suc k))
  → N.read-term (V.Value.term (T.exposed ts e)) ≡ NT.exposed (native ts) e
exposed-exact (T.end D) e = refl
exposed-exact {rs = a St.∷ rs} (T.bind D ts) e = St.fin-cases
  (λ e → N.read-term (V.Value.term (T.exposed (T.bind {a = a} D ts) e)) ≡ NT.exposed (native (T.bind {a = a} D ts)) e) e
  (fold-exact (T.bind D ts)) (λ q → cong (Raw.lam (N.read-type D)) (exposed-exact ts q))

private
  map-maybe : {X Y : Set} → (X → Y) → Maybe X → Maybe Y
  map-maybe f nothing = nothing
  map-maybe f (just x) = just (f x)

-- Fixed telescope ranks determine the Pi prefix. This proof-side parser
-- performs no reduction and is not part of any normal constructor.
parse : (rs : St.Ranks k) → Native.Term n → Maybe (NT.Telescope n rs r)
parse St.[] D = just (NT.end D)
parse (a St.∷ rs) (Raw.pi D E) = map-maybe (NT.bind D) (parse rs E)
parse (a St.∷ rs) _ = nothing

parse-fold : {rs : St.Ranks k} (ts : NT.Telescope n rs r)
  → parse rs (NT.term ts) ≡ just ts
parse-fold (NT.end D) = refl
parse-fold (NT.bind D ts) = cong (map-maybe (NT.bind D)) (parse-fold ts)

fold-injective : {rs : St.Ranks k} (ts us : NT.Telescope n rs r)
  → NT.term ts ≡ NT.term us → ts ≡ us
fold-injective {rs = rs} ts us eq = Maybe.just-inj ts us
  (sym (parse-fold ts) ∙ cong (parse rs) eq ∙ parse-fold us)

exposed-congruence : {rs : St.Ranks k} (ts us : NT.Telescope n rs r)
  → NT.term ts ≡ NT.term us → (e : Fin (suc k)) → NT.exposed ts e ≡ NT.exposed us e
exposed-congruence ts us eq e = cong (λ vs → NT.exposed vs e) (fold-injective ts us eq)

cut-congruence : {rs : St.Ranks k} (ts us : NT.Telescope n rs r)
  → NT.term ts ≡ NT.term us → (j : Fin (suc k)) (d : Nat)
  → NT.term (NT.cut ts j d) ≡ NT.term (NT.cut us j d)
cut-congruence ts us eq j d = cong (λ vs → NT.term (NT.cut vs j d)) (fold-injective ts us eq)

domain-congruence : {rs : St.Ranks k} (ts us : NT.Telescope n rs r)
  → NT.term ts ≡ NT.term us → (j : Fin k)
  → NT.term (NT.domain-telescope ts j) ≡ NT.term (NT.domain-telescope us j)
domain-congruence ts us eq j = cong (λ vs → NT.term (NT.domain-telescope vs j)) (fold-injective ts us eq)

native-cut : {Γ : Native.Context n} {Δ : C.Context n} {rs : St.Ranks k}
  (ts : T.Telescope Γ Δ rs r) (j : Fin (suc k)) (d : Nat)
  → native (T.cut ts j d) ≡ NT.cut (native ts) j d
native-cut (T.end D) j d = St.fin-cases
  (λ j → native (T.cut (T.end D) j d) ≡ NT.cut (native (T.end D)) j d) j refl (λ ())
native-cut {rs = a St.∷ rs} (T.bind D ts) j d = St.fin-cases
  (λ j → native (T.cut (T.bind {a = a} D ts) j d) ≡ NT.cut (native (T.bind {a = a} D ts)) j d) j
  refl (λ q → cong (NT.bind (N.read-type D)) (native-cut ts q d))

native-domain : {Γ : Native.Context n} {Δ : C.Context n} {rs : St.Ranks k}
  (ts : T.Telescope Γ Δ rs r) (j : Fin k)
  → native (T.domain ts j) ≡ NT.domain-telescope (native ts) j
native-domain (T.end D) ()
native-domain {rs = a St.∷ rs} (T.bind D ts) j = St.fin-cases
  (λ j → native (T.domain (T.bind {a = a} D ts) j) ≡ NT.domain-telescope (native (T.bind {a = a} D ts)) j) j
  refl (λ q → cong (NT.bind (N.read-type D)) (native-domain ts q))
