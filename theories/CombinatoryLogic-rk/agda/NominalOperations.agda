{-# OPTIONS --cubical --safe --guardedness #-}
module NominalOperations where
open import PTSPrelude
import NormalizedNaturalModel as M
import NormalizedModelComprehension as C
import NormalizedModelLogical as L
import NormalizedSubstitution as NS
import NormalizedInference as I
import NormalizedFamilies as F

-- Nominal carriers retain every original native typing witness.
record Con : Set where
  constructor con
  field rawCon : M.Con
open Con public
record Ty (Γ : Con) (r : Nat) : Set where
  constructor ty
  field rawTy : M.Ty (rawCon Γ) r
open Ty public
record Tm (Γ : Con) : Set where
  constructor tm
  field rawTm : M.Tm (rawCon Γ)
open Tm public
record Sub (Γ Δ : Con) : Set where
  constructor sub
  field rawSub : M.Sub (rawCon Γ) (rawCon Δ)
open Sub public

RankedTy : Con → Set
RankedTy Γ = Σ Nat (Ty Γ)
rawRanked : {Γ : Con} → RankedTy Γ → M.RankedTy (rawCon Γ)
rawRanked X = fst X , rawTy (snd X)
wrapRanked : {Γ : Con} → M.RankedTy (rawCon Γ) → RankedTy Γ
wrapRanked X = fst X , ty (snd X)

tyOf : {Γ : Con} → Tm Γ → RankedTy Γ
tyOf {Γ} t = wrapRanked {Γ} (M.tyOf {rawCon Γ} (rawTm t))

abstract
  native-guard : {Γ : Con} {r : Nat} {A : Ty Γ r} {t : Tm Γ}
    → tyOf {Γ} t ≡ (r , A) → M.tyOf {rawCon Γ} (rawTm t) ≡ (r , rawTy A)
  native-guard p = cong rawRanked p

con-isSet : isSet Con
con-isSet Γ Δ p q i j = con (M.con-isSet (rawCon Γ) (rawCon Δ)
  (cong rawCon p) (cong rawCon q) i j)
ty-isSet : {Γ : Con} {r : Nat} → isSet (Ty Γ r)
ty-isSet A B p q i j = ty (F.nf-isSet (rawTy A) (rawTy B)
  (cong rawTy p) (cong rawTy q) i j)
tm-isSet : {Γ : Con} → isSet (Tm Γ)
tm-isSet t u p q i j = tm (I.tm-isSet (rawTm t) (rawTm u)
  (cong rawTm p) (cong rawTm q) i j)
sub-isSet : {Γ Δ : Con} → isSet (Sub Γ Δ)
sub-isSet σ τ p q i j = sub (NS.sub-isSet (rawSub σ) (rawSub τ)
  (cong rawSub p) (cong rawSub q) i j)
rankedSet : {Γ : Con} → isSet (RankedTy Γ)
rankedSet = isSetΣ isSetℕ (λ _ → ty-isSet)

ε : Con
ε = con M.ε
ext : (Γ : Con) {r : Nat} → Ty Γ r → Con
ext Γ A = con (M.ext (rawCon Γ) (rawTy A))
id : {Γ : Con} → Sub Γ Γ
id {Γ} = sub (M.id {rawCon Γ})
comp : {Γ Δ Θ : Con} → Sub Δ Θ → Sub Γ Δ → Sub Γ Θ
comp {Γ} {Δ} {Θ} σ τ = sub (M.comp {rawCon Γ} {rawCon Δ} {rawCon Θ} (rawSub σ) (rawSub τ))
eps : {Γ : Con} → Sub Γ ε
eps {Γ} = sub (C.eps {rawCon Γ})
subTy : {Γ Δ : Con} {r : Nat} → Ty Δ r → Sub Γ Δ → Ty Γ r
subTy {Γ} {Δ} {r} A σ = ty (M.subTy {rawCon Γ} {rawCon Δ} {r} (rawTy A) (rawSub σ))
subRanked : {Γ Δ : Con} → RankedTy Δ → Sub Γ Δ → RankedTy Γ
subRanked {Γ} {Δ} X σ = fst X , subTy {Γ} {Δ} (snd X) σ
subTm : {Γ Δ : Con} → Tm Δ → Sub Γ Δ → Tm Γ
subTm {Γ} {Δ} t σ = tm (M.subTm {rawCon Γ} {rawCon Δ} (rawTm t) (rawSub σ))
fstS : {Γ Δ : Con} {r : Nat} {A : Ty Δ r} → Sub Γ (ext Δ A) → Sub Γ Δ
fstS {Γ} {Δ} {r} {A} σ = sub (C.fstS {rawCon Γ} {rawCon Δ} {r} {rawTy A} (rawSub σ))
sndS : {Γ Δ : Con} {r : Nat} {A : Ty Δ r} → Sub Γ (ext Δ A) → Tm Γ
sndS {Γ} {Δ} {r} {A} σ = tm (C.sndS {rawCon Γ} {rawCon Δ} {r} {rawTy A} (rawSub σ))
pair : {Γ Δ : Con} {r : Nat} {A : Ty Δ r} (σ : Sub Γ Δ) (t : Tm Γ)
  → tyOf {Γ} t ≡ (r , subTy {Γ} {Δ} A σ) → Sub Γ (ext Δ A)
pair {Γ} {Δ} {r} {A} σ t p = sub (C.pair {rawCon Γ} {rawCon Δ} {r} {rawTy A}
  (rawSub σ) (rawTm t) (native-guard {Γ} {r} {subTy {Γ} {Δ} A σ} {t} p))
universe : {Γ : Con} → Nat → Ty Γ zero
universe {Γ} r = ty (M.universe {rawCon Γ} r)
univ : {Γ : Con} → Nat → Tm Γ
univ {Γ} r = tm (M.univ {rawCon Γ} r)
El : {Γ : Con} (r : Nat) (t : Tm Γ) → tyOf {Γ} t ≡ (zero , universe {Γ} r) → Ty Γ r
El {Γ} r t p = ty (M.El {rawCon Γ} r (rawTm t) (native-guard {Γ} {zero} {universe {Γ} r} {t} p))
Pi : {Γ : Con} {a b : Nat} (A : Ty Γ a) → Ty (ext Γ A) b → Ty Γ (max (suc a) b)
Pi {Γ} {a} {b} A B = ty (M.Pi {rawCon Γ} {a} {b} (rawTy A) (rawTy B))

