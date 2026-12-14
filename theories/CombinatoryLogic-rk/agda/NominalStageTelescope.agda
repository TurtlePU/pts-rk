{-# OPTIONS --cubical --safe --guardedness #-}
module NominalStageTelescope where
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma.Base using (_×_)
open import NominalModel using (Model)
open import NominalModelCodes using (CodeLaws)
import NominalModelCodes as Codes
import NominalStructure
import NominalOperations as N
import NormalizedNaturalModel as M
import NativeCatalogueTelescope as T
import CatalogueStages as St
import BoundedReduction as R

module Telescope (m : Model) where
  open NominalStructure.Structure m
  open St using (Ranks; []; _∷_; product-rank; take-ranks)
  data Tel (Γ : Con) : ∀ {n} → Ranks n → Set where
    done : Tel Γ []
    step : ∀ {n a} {rs : Ranks n} (A : Ty Γ a) → Tel (ext Γ A) rs → Tel Γ (a ∷ rs)
  end : ∀ {Γ n} {rs : Ranks n} → Tel Γ rs → Con
  end {Γ} done = Γ
  end (step A ts) = end ts
  fold : ∀ {Γ n r} {rs : Ranks n} (ts : Tel Γ rs) → Ty (end ts) r → Ty Γ (product-rank rs r)
  fold done D = D
  fold (step A ts) D = Pi A (fold ts D)
  prefix : ∀ {Γ n} {rs : Ranks n} (ts : Tel Γ rs) (j : Fin (suc n)) → Tel Γ (take-ranks rs j)
  prefix done j = St.fin-cases (λ j → Tel _ (take-ranks [] j)) j done (λ ())
  prefix (step {a = a} {rs = rs} A ts) j = St.fin-cases
    (λ j → Tel _ (take-ranks (a ∷ rs) j)) j done (λ q → step A (prefix ts q))
  domain : ∀ {Γ n} {rs : Ranks n} (ts : Tel Γ rs) (j : Fin n) → Tel Γ (St.domain-prefix-ranks rs j)
  domain done ()
  domain (step {a = a} {rs = rs} A ts) j = St.fin-cases
    (λ j → Tel _ (St.domain-prefix-ranks (a ∷ rs) j)) j done (λ q → step A (domain ts q))

module Agreement (m : Model) (laws : CodeLaws m) where
  open NominalStructure.Structure m
  open NominalStructure using (code)
  open Codes.Laws m laws
  open Telescope m
  private variable n r : Nat
  retail : {k : Nat} {rs : St.Ranks n} → T.Telescope k rs r → Nat → T.Telescope k rs zero
  retail (T.end t) d = T.end (R.U d)
  retail (T.bind A ts) d = T.bind A (retail ts d)

  read : {Γ : Con} {rs : St.Ranks n} → Tel Γ rs → T.Telescope (M.length (N.rawCon Γ)) rs zero
  read done = T.end (R.U zero)
  read (step A ts) = T.bind (code A) (read ts)

  Agrees : {Γ : Con} {rs : St.Ranks n} → Tel Γ rs → T.Telescope (M.length (N.rawCon Γ)) rs r → Set
  Agrees ts us = read ts ≡ retail us zero

  retail-idempotent : {k : Nat} {rs : St.Ranks n} (ts : T.Telescope k rs r) (d e : Nat)
    → retail (retail ts d) e ≡ retail ts e
  retail-idempotent (T.end t) d e = refl
  retail-idempotent (T.bind A ts) d e = cong (T.bind A) (retail-idempotent ts d e)

  cut-retail : {k : Nat} {rs : St.Ranks n} (ts : T.Telescope k rs r) (j : Fin (suc n)) (d e : Nat)
    → T.cut (retail ts d) j e ≡ T.cut ts j e
  cut-retail {r = r} (T.end t) j d e = St.fin-cases
    (λ j → T.cut (retail (T.end {r = r} t) d) j e ≡ T.cut (T.end {r = r} t) j e) j refl (λ ())
  cut-retail {rs = a St.∷ rs} (T.bind A ts) j d e = St.fin-cases
    (λ j → T.cut (retail (T.bind {a = a} A ts) d) j e ≡ T.cut (T.bind {a = a} A ts) j e) j refl
    (λ q → cong (T.bind A) (cut-retail ts q d e))

  retail-cut : {k : Nat} {rs : St.Ranks n} (ts : T.Telescope k rs r) (j : Fin (suc n)) (d e : Nat)
    → retail (T.cut ts j d) e ≡ T.cut ts j e
  retail-cut {r = r} (T.end t) j d e = St.fin-cases
    (λ j → retail (T.cut (T.end {r = r} t) j d) e ≡ T.cut (T.end {r = r} t) j e) j refl (λ ())
  retail-cut {rs = a St.∷ rs} (T.bind A ts) j d e = St.fin-cases
    (λ j → retail (T.cut (T.bind {a = a} A ts) j d) e ≡ T.cut (T.bind {a = a} A ts) j e) j refl
    (λ q → cong (T.bind A) (retail-cut ts q d e))

  domain-retail : {k : Nat} {rs : St.Ranks n} (ts : T.Telescope k rs r) (j : Fin n) (d : Nat)
    → T.domain-telescope (retail ts d) j ≡ T.domain-telescope ts j
  domain-retail (T.end t) () d
  domain-retail {rs = a St.∷ rs} (T.bind A ts) j d = St.fin-cases
    (λ j → T.domain-telescope (retail (T.bind {a = a} A ts) d) j ≡ T.domain-telescope (T.bind {a = a} A ts) j) j refl
    (λ q → cong (T.bind A) (domain-retail ts q d))

  read-prefix : {Γ : Con} {rs : St.Ranks n} (ts : Tel Γ rs) (j : Fin (suc n))
    → read (prefix ts j) ≡ T.cut (read ts) j zero
  read-prefix done j = St.fin-cases
    (λ j → read (prefix done j) ≡ T.cut (read done) j zero) j refl (λ ())
  read-prefix (step {a = a} A ts) j = St.fin-cases
    (λ j → read (prefix (step {a = a} A ts) j) ≡ T.cut (read (step {a = a} A ts)) j zero) j refl
    (λ q → cong (T.bind (code A)) (read-prefix ts q))

  read-domain : {Γ : Con} {rs : St.Ranks n} (ts : Tel Γ rs) (j : Fin n)
    → read (domain ts j) ≡ retail (T.domain-telescope (read ts) j) zero
  read-domain done ()
  read-domain (step {a = a} A ts) j = St.fin-cases
    (λ j → read (domain (step {a = a} A ts) j) ≡ retail (T.domain-telescope (read (step {a = a} A ts)) j) zero) j refl
    (λ q → cong (T.bind (code A)) (read-domain ts q))

  prefix-agrees : {Γ : Con} {rs : St.Ranks n} (ts : Tel Γ rs)
    (us : T.Telescope (M.length (N.rawCon Γ)) rs r) → Agrees ts us
    → (j : Fin (suc n)) (d : Nat) → Agrees (prefix ts j) (T.cut us j d)
  prefix-agrees ts us h j d = read-prefix ts j ∙ cong (λ v → T.cut v j zero) h
    ∙ cut-retail us j zero zero ∙ sym (retail-cut us j d zero)

  domain-agrees : {Γ : Con} {rs : St.Ranks n} (ts : Tel Γ rs)
    (us : T.Telescope (M.length (N.rawCon Γ)) rs r) → Agrees ts us
    → (j : Fin n) → Agrees (domain ts j) (T.domain-telescope us j)
  domain-agrees ts us h j = read-domain ts j ∙ cong (λ v → retail (T.domain-telescope v j) zero) h
    ∙ cong (λ v → retail v zero) (domain-retail us j zero)

  fold-universe-code : {Γ : Con} {rs : St.Ranks n} (ts : Tel Γ rs) (d : Nat)
    → code (fold ts (universe d)) ≡ T.term (retail (read ts) d)
  fold-universe-code done d = universe-code d
  fold-universe-code (step A ts) d = Pi-code A (fold ts (universe d))
    ∙ cong (R.pi (code A)) (fold-universe-code ts d)

  exposed-type-code : {Γ : Con} {rs : St.Ranks n} (ts : Tel Γ rs)
    (us : T.Telescope (M.length (N.rawCon Γ)) rs r) → Agrees ts us
    → (e : Fin (suc n))
    → code (fold (prefix ts e) (universe (St.suffix-rank rs r e))) ≡ T.exposed-type us e
  exposed-type-code {r = r} {rs = rs} ts us h e = fold-universe-code (prefix ts e) d
    ∙ cong (λ v → T.term (retail v d)) (prefix-agrees ts us h e d)
    ∙ cong T.term (retail-idempotent (T.cut us e d) zero d ∙ retail-cut us e d d)
    ∙ sym (T.type-as-prefix us e)
    where d = St.suffix-rank rs r e
