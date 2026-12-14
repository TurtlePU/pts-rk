{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryMetadataUniqueness where

-- Full annotated DATA uniqueness. Original typing recovers the domain,
-- opened codomain and numeric labels erased by native application readback.
-- Both compiler environments are related explicitly; no eta rule is used.
open import PTSPrelude
open import Cubical.Data.Empty using (⊥; rec)
open import Cubical.Data.Sigma.Base using (_×_)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
import CombinatoryCanonicalMetadata as Canon
import CombinatoryMetadataTyping as Meta
import CombinatoryCanonicalInputs as Normal
import DependentStrongImages as Strong
import NativeTyping as Native
import NativeInversion as Inversion
import NativeRanks as Ranks
import NativeConfluence as Confluence
import BoundedReduction as R
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

private
  Parts : Native.Term n → Native.Term n → Set
  Parts (R.U i) (R.U j) = i ≡ j
  Parts (R.var i) (R.var j) = i ≡ j
  Parts (R.pi A b) (R.pi A′ b′) = (A ≡ A′) × (b ≡ b′)
  Parts (R.lam A b) (R.lam A′ b′) = (A ≡ A′) × (b ≡ b′)
  Parts (R.app f x) (R.app g y) = (f ≡ g) × (x ≡ y)
  Parts _ _ = ⊥
  parts-refl : (t : Native.Term n) → Parts t t
  parts-refl (R.U i) = refl
  parts-refl (R.var i) = refl
  parts-refl (R.pi A b) = refl , refl
  parts-refl (R.lam A b) = refl , refl
  parts-refl (R.app f x) = refl , refl
  parts : {t u : Native.Term n} → t ≡ u → Parts t u
  parts {t = t} e = subst (Parts t) e (parts-refl t)

  normal : {Δ : C.Context n} {t : T.Code n} (p : Canon.Canonical Δ t) → R.Normal (Meta.read p)
  normal p = Strong.readback-normal (Normal.strong (Canon.normal p))

  rank-unique : {Γ : Native.Context n} {t u : Native.Term n} {a b : Nat}
    → Native.Typ Γ t (R.U a) → Native.Typ Γ u (R.U b) → t ≡ u → a ≡ b
  rank-unique {Γ = Γ} {b = b} h k e = Ranks.sort-rank-unique h
    (subst (λ v → Native.Typ Γ v (R.U b)) (sym e) k)

mutual
  unique : {Γ : Native.Context n} {Δ Θ : C.Context n} {t u : T.Code n}
    → Δ ≡ Θ → (p : Canon.Canonical Δ t) (q : Canon.Canonical Θ u)
    → Meta.Proper Γ p → Meta.Proper Γ q → Meta.read p ≡ Meta.read q → t ≡ u
  unique δ (Canon.universe i) (Canon.universe j) hp hq e = cong T.universe (parts e)
  unique δ (Canon.universe i) (Canon.neutral (Canon.free j)) hp hq e = rec (parts e)
  unique δ (Canon.universe i) (Canon.neutral (Canon.application a b D body nD nb nf nx)) hp hq e = rec (parts e)
  unique δ (Canon.universe i) (Canon.function a D body nD nb) hp hq e = rec (parts e)
  unique δ (Canon.universe i) (Canon.product a b D body nD nb) hp hq e = rec (parts e)
  unique δ (Canon.neutral (Canon.free i)) (Canon.universe j) hp hq e = rec (parts e)
  unique δ (Canon.neutral (Canon.application a b D body nD nb nf nx)) (Canon.universe j) hp hq e = rec (parts e)
  unique δ (Canon.neutral p) (Canon.neutral q) hp hq e = neutral-unique δ p q hp hq e
  unique δ (Canon.neutral (Canon.free i)) (Canon.function a D body nD nb) hp hq e = rec (parts e)
  unique δ (Canon.neutral (Canon.application a b D body nD nb nf nx)) (Canon.function a′ D′ body′ nD′ nb′) hp hq e = rec (parts e)
  unique δ (Canon.neutral (Canon.free i)) (Canon.product a b D body nD nb) hp hq e = rec (parts e)
  unique δ (Canon.neutral (Canon.application a b D body nD nb nf nx)) (Canon.product a′ b′ D′ body′ nD′ nb′) hp hq e = rec (parts e)
  unique δ (Canon.function a D body nD nb) (Canon.universe i) hp hq e = rec (parts e)
  unique δ (Canon.function a D body nD nb) (Canon.neutral (Canon.free i)) hp hq e = rec (parts e)
  unique δ (Canon.function a D body nD nb) (Canon.neutral (Canon.application a′ b′ D′ body′ nD′ nb′ nf nx)) hp hq e = rec (parts e)
  unique {Γ = Γ} δ (Canon.function a D body nD nb) (Canon.function a′ D′ body′ nD′ nb′)
    (hD , pD , pb) (hD′ , qD , qb) e =
    λ i → C.compile-fixed (δ i) (ae i) (de i) (be i)
    where
    d = fst (parts e)
    b = snd (parts e)
    ae = rank-unique hD hD′ d
    de = unique δ nD nD′ pD qD d
    be = unique (λ i → Atom.extend (δ i) (ae i) (de i)) nb nb′ pb
      (subst (λ Ξ → Meta.Proper Ξ nb′) (sym (cong (Native.extend Γ) d)) qb) b
  unique δ (Canon.function a D body nD nb) (Canon.product a′ b′ D′ body′ nD′ nb′) hp hq e = rec (parts e)
  unique δ (Canon.product a b D body nD nb) (Canon.universe i) hp hq e = rec (parts e)
  unique δ (Canon.product a b D body nD nb) (Canon.neutral (Canon.free i)) hp hq e = rec (parts e)
  unique δ (Canon.product a b D body nD nb) (Canon.neutral (Canon.application a′ b′ D′ body′ nD′ nb′ nf nx)) hp hq e = rec (parts e)
  unique δ (Canon.product a b D body nD nb) (Canon.function a′ D′ body′ nD′ nb′) hp hq e = rec (parts e)
  unique {Γ = Γ} δ (Canon.product a b D body nD nb) (Canon.product a′ b′ D′ body′ nD′ nb′)
    (hD , hb , pD , pb) (hD′ , hb′ , qD , qb) e =
    λ i → Atom.product (δ i) (ae i) (bre i) (de i) (be i)
    where
    d = fst (parts e)
    eb = snd (parts e)
    context = cong (Native.extend Γ) d
    ae = rank-unique hD hD′ d
    bre = rank-unique hb (subst (λ Ξ → Native.Typ Ξ (Meta.read nb′) (R.U b′)) (sym context) hb′) eb
    de = unique δ nD nD′ pD qD d
    be = unique (λ i → Atom.extend (δ i) (ae i) (de i)) nb nb′ pb
      (subst (λ Ξ → Meta.Proper Ξ nb′) (sym context) qb) eb

  neutral-unique : {Γ : Native.Context n} {Δ Θ : C.Context n} {t u : T.Code n}
    → Δ ≡ Θ → (p : Canon.Neutral Δ t) (q : Canon.Neutral Θ u)
    → Meta.ProperNeutral Γ p → Meta.ProperNeutral Γ q
    → Meta.read (Canon.neutral p) ≡ Meta.read (Canon.neutral q) → t ≡ u
  neutral-unique δ (Canon.free i) (Canon.free j) hp hq e = cong T.var (parts e)
  neutral-unique δ (Canon.free i) (Canon.application a b D body nD nb nf nx) hp hq e = rec (parts e)
  neutral-unique δ (Canon.application a b D body nD nb nf nx) (Canon.free i) hp hq e = rec (parts e)
  neutral-unique {Γ = Γ} δ
    (Canon.application a b D body nD nb nf nx) (Canon.application a′ b′ D′ body′ nD′ nb′ nf′ nx′)
    (hD , hb , hf , hx , pD , pb , pf , px) (hD′ , hb′ , hf′ , hx′ , qD , qb , qf , qx) e =
    λ i → T.application (ae i) (bre i) (de i)
      (C.compile-fixed (δ i) (ae i) (de i) (be i)) (fe i) (xe i)
    where
    ef = fst (parts e)
    ex = snd (parts e)
    hf″ = subst (λ v → Native.Typ Γ v (R.pi (Meta.read nD′) (Meta.read nb′))) (sym ef) hf′
    shape = Confluence.pi-injective (Inversion.uniqueness hf hf″)
    d = Confluence.normal-beta-unique (normal nD) (normal nD′) (fst shape)
    eb = Confluence.normal-beta-unique (normal nb) (normal nb′) (snd shape)
    context = cong (Native.extend Γ) d
    ae = rank-unique hD hD′ d
    bre = rank-unique hb (subst (λ Ξ → Native.Typ Ξ (Meta.read nb′) (R.U b′)) (sym context) hb′) eb
    de = unique δ nD nD′ pD qD d
    be = unique (λ i → Atom.extend (δ i) (ae i) (de i)) nb nb′ pb
      (subst (λ Ξ → Meta.Proper Ξ nb′) (sym context) qb) eb
    fe = neutral-unique δ nf nf′ pf qf ef
    xe = unique δ nx nx′ px qx ex

import CombinatoryRawBracket as RawCode
import DependentBracketImages as Images
import CombinatoryInferredResult as Infer

-- The stronger metadata invariant makes native beta complete for literal
-- annotated code equality, including the fields ignored by raw readback.
beta-complete : {Γ : Native.Context n} {Δ : C.Context n} {t u : T.Code n}
  (p : Canon.Canonical Δ t) (q : Canon.Canonical Δ u)
  → Meta.Proper Γ p → Meta.Proper Γ q
  → Native.Beta (Images.expand (RawCode.erase t)) (Images.expand (RawCode.erase u)) → t ≡ u
beta-complete p q hp hq e = unique refl p q hp hq
  (Confluence.normal-results-coherent e
    (Strong.readback-sound (Normal.strong (Canon.normal p)))
    (Strong.readback-sound (Normal.strong (Canon.normal q))) (normal p) (normal q))

-- A canonical subject determines its canonical inferred type and rank as
-- well. These are whole proof-free records, not only term projections.
inferred-unique : {Γ : Native.Context n} {Δ Θ : C.Context n} {t u V W : T.Code n} {r s : Nat}
  → Δ ≡ Θ
  → (pt : Canon.Canonical Δ t) (pu : Canon.Canonical Θ u)
  → (pV : Canon.Canonical Δ V) (pW : Canon.Canonical Θ W)
  → Meta.Proper Γ pt → Meta.Proper Γ pu → Meta.Proper Γ pV → Meta.Proper Γ pW
  → Native.Typ Γ (Meta.read pt) (Meta.read pV)
  → Native.Typ Γ (Meta.read pu) (Meta.read pW)
  → Native.Typ Γ (Meta.read pV) (R.U r)
  → Native.Typ Γ (Meta.read pW) (R.U s)
  → Native.Beta (Meta.read pt) (Meta.read pu)
  → Infer.inferred t V r ≡ Infer.inferred u W s
inferred-unique {Γ = Γ} δ pt pu pV pW properT properU properV properW ht hu hV hW eq =
  λ i → Infer.inferred (term-path i) (type-path i) (rank-path i)
  where
  read-term = Confluence.normal-beta-unique (normal pt) (normal pu) eq
  other-typing = subst (λ v → Native.Typ Γ v (Meta.read pW)) (sym read-term) hu
  read-type = Confluence.normal-beta-unique (normal pV) (normal pW) (Inversion.uniqueness ht other-typing)
  term-path = unique δ pt pu properT properU read-term
  type-path = unique δ pV pW properV properW read-type
  rank-path = rank-unique hV hW read-type
