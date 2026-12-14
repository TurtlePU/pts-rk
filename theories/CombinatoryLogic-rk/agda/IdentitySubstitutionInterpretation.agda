{-# OPTIONS --cubical --safe --guardedness #-}
module IdentitySubstitutionInterpretation where

-- A total, functional interpretation of universe/El and identity-substitution
-- point constructors, into the actual native normal model. Source is a minimal
-- signature with no contexts, products, application or quotient paths; it is
-- NOT the literal Combinatory QIIRT. All recursion is checked by Agda.
open import PTSPrelude
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Foundations.Prelude using (isProp→PathP)
import NormalizedNaturalModel as M
import NormalizedInference as I
import NormalizedFamilies as F
import BoundedReduction as Raw

module Source where
  data Ty : Nat → Set
  data Tm : Set
  RankedTy : Set
  RankedTy = Σ Nat Ty
  tyOf : Tm → RankedTy
  subRanked : RankedTy → RankedTy

  data Ty where
    U : Nat → Ty zero
    sub : ∀ {r} → Ty r → Ty r
    El : (r : Nat) (t : Tm) → tyOf t ≡ (zero , U r) → Ty r

  data Tm where
    univ : Nat → Tm
    sub : Tm → Tm

  subRanked X = fst X , sub (snd X)
  tyOf (univ i) = zero , U zero
  tyOf (sub t) = subRanked (tyOf t)

-- The algebra is abstract only during the graph proof. The concrete native
-- instance below supplies every operation and law; interpretation totality
-- and computed-type compatibility are not fields.
record Model : Set₁ where
  field
    Ty : Nat → Set
    Tm : Set
  RankedTy : Set
  RankedTy = Σ Nat Ty
  field
    tyOf : Tm → RankedTy
    universe : Nat → Ty zero
    univ : Nat → Tm
    univ-type : (r : Nat) → tyOf (univ r) ≡ (zero , universe zero)
    subTy : ∀ {r} → Ty r → Ty r
    subTm : Tm → Tm
  subRanked : RankedTy → RankedTy
  subRanked (r , A) = r , subTy A
  field
    type-sub : (t : Tm) → tyOf (subTm t) ≡ subRanked (tyOf t)
    El : (r : Nat) (t : Tm) → tyOf t ≡ (zero , universe r) → Ty r
    rankedSet : isSet RankedTy

module Graph (L : Model) where
  module S = Source
  open Model L

  -- Relations carry target values without recursively interpreting tyOf t.
  TmGraph : S.Tm → Tm → Set
  TmGraph (S.univ r) u = u ≡ univ r
  TmGraph (S.sub t) u = Σ Tm (λ v → TmGraph t v × (u ≡ subTm v))

  TyGraph : ∀ {r} → S.Ty r → Ty r → Set
  TyGraph (S.U r) B = B ≡ universe r
  TyGraph (S.sub A) B = Σ _ (λ C → TyGraph A C × (B ≡ subTy C))
  TyGraph (S.El r t p) B = Σ Tm (λ u → TmGraph t u ×
    Σ (tyOf u ≡ (zero , universe r)) (λ q → B ≡ El r u q))

  RankedGraph : S.RankedTy → RankedTy → Set
  RankedGraph (r , A) X = Σ (Ty r) (λ B → TyGraph A B × (X ≡ (r , B)))

  universe-unique : {r : Nat} {X : RankedTy}
    → RankedGraph (zero , S.U r) X → X ≡ (zero , universe r)
  universe-unique (B , p , q) = q ∙ cong (λ C → zero , C) p

  -- Structural induction on t builds the graph of its computed type.
  -- No recursive call interprets the synthesized source type.
  graph-type : (t : S.Tm) {u : Tm} → TmGraph t u
    → RankedGraph (S.tyOf t) (tyOf u)
  graph-type (S.univ r) p = universe zero , refl , cong tyOf p ∙ univ-type r
  graph-type (S.sub t) (v , g , p) with graph-type t g
  ... | A , h , q = subTy A , (A , h , refl) ,
    cong tyOf p ∙ type-sub v ∙ cong subRanked q

  graph-guard : (t : S.Tm) {u : Tm} (g : TmGraph t u) (r : Nat)
    → S.tyOf t ≡ (zero , S.U r) → tyOf u ≡ (zero , universe r)
  graph-guard t {u} g r p =
    universe-unique (subst (λ Y → RankedGraph Y (tyOf u)) p (graph-type t g))

  -- BEGINIDENTITYGRAPHTOTALITY
  totalTm : (t : S.Tm) → Σ Tm (TmGraph t)
  totalTm (S.univ r) = univ r , refl
  totalTm (S.sub t) with totalTm t
  ... | u , g = subTm u , u , g , refl

  totalTy : ∀ {r} (A : S.Ty r) → Σ (Ty r) (TyGraph A)
  totalTy (S.U r) = universe r , refl
  totalTy (S.sub A) with totalTy A
  ... | B , g = subTy B , B , g , refl
  totalTy (S.El r t p) with totalTm t
  ... | u , g = El r u q , u , g , q , refl
    where q = graph-guard t g r p
  -- ENDIDENTITYGRAPHTOTALITY

  uniqueTm : (t : S.Tm) {u v : Tm} → TmGraph t u → TmGraph t v → u ≡ v
  uniqueTm (S.univ r) p q = p ∙ sym q
  uniqueTm (S.sub t) (u , g , p) (v , h , q) = p ∙ cong subTm (uniqueTm t g h) ∙ sym q

  El-cong : (r : Nat) {u v : Tm} (p : u ≡ v)
    (q : tyOf u ≡ (zero , universe r)) (q′ : tyOf v ≡ (zero , universe r))
    → El r u q ≡ El r v q′
  El-cong r p q q′ i = El r (p i)
    (isProp→PathP (λ j → rankedSet (tyOf (p j)) (zero , universe r)) q q′ i)

  uniqueTy : ∀ {r} (A : S.Ty r) {B C : Ty r}
    → TyGraph A B → TyGraph A C → B ≡ C
  uniqueTy (S.U r) p q = p ∙ sym q
  uniqueTy (S.sub A) (B , g , p) (C , h , q) = p ∙ cong subTy (uniqueTy A g h) ∙ sym q
  uniqueTy (S.El r t p) (u , g , q , e) (v , h , q′ , e′) =
    e ∙ El-cong r (uniqueTm t g h) q q′ ∙ sym e′

  recTm : S.Tm → Tm
  recTm t = fst (totalTm t)

  recTy : ∀ {r} → S.Ty r → Ty r
  recTy A = fst (totalTy A)

  recRanked : S.RankedTy → RankedTy
  recRanked (r , A) = r , recTy A

  ranked-unique : (X : S.RankedTy) {Y Z : RankedTy}
    → RankedGraph X Y → RankedGraph X Z → Y ≡ Z
  ranked-unique (r , A) (B , g , p) (C , h , q) =
    p ∙ cong (λ D → r , D) (uniqueTy A g h) ∙ sym q

  -- The recursive constructions are finished before extracting recType.
  -- Its use of totalTy at tyOf t is therefore an ordinary terminating call.
  recType : (t : S.Tm) → tyOf (recTm t) ≡ recRanked (S.tyOf t)
  recType t = ranked-unique (S.tyOf t) (graph-type t (snd (totalTm t)))
    (recTy (snd (S.tyOf t)) , snd (totalTy (snd (S.tyOf t))) , refl)

  subTm-law : (t : S.Tm)
    → recTm (S.sub t) ≡ subTm (recTm t)
  subTm-law t = refl

  subTy-law : ∀ {r} (A : S.Ty r)
    → recTy (S.sub A) ≡ subTy (recTy A)
  subTy-law A = refl

  recGuard : (r : Nat) (t : S.Tm) → S.tyOf t ≡ (zero , S.U r)
    → tyOf (recTm t) ≡ (zero , universe r)
  recGuard r t p = recType t ∙ cong recRanked p

  El-law : (r : Nat) (t : S.Tm) (p : S.tyOf t ≡ (zero , S.U r))
    → recTy (S.El r t p) ≡ El r (recTm t) (recGuard r t p)
  El-law r t p = El-cong r refl (graph-guard t (snd (totalTm t)) r p) (recGuard r t p)

native : M.Con → Model
native Γ = record
  { Ty = M.Ty Γ
  ; Tm = M.Tm Γ
  ; tyOf = M.tyOf {Γ}
  ; universe = M.universe {Γ}
  ; univ = M.univ {Γ}
  ; univ-type = M.univ-type {Γ}
  ; subTy = λ A → M.subTy {Γ} {Γ} A (M.id {Γ = Γ})
  ; subTm = λ t → M.subTm {Γ} {Γ} t (M.id {Γ = Γ})
  ; type-sub = λ t → M.type-sub {Γ} {Γ} t (M.id {Γ = Γ})
  ; El = M.El {Γ}
  ; rankedSet = M.rankedSet {Γ = Γ}
  }

module Interpret (Γ : M.Con) where
  open Graph (native Γ) public

  -- Projection computation tests do not assert equality of whole records.
  univ-code : (r : Nat) → I.body (recTm (Source.univ r)) ≡ Raw.U r
  univ-code r = refl

  decode-code : (r : Nat) → F.term (recTy (Source.El zero (Source.univ r) refl)) ≡ Raw.U r
  decode-code r = refl
