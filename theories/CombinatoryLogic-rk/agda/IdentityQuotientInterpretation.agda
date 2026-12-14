{-# OPTIONS --cubical --safe --guardedness #-}
module IdentityQuotientInterpretation where

-- A minimal computed-type quotient signature, not the full PTS QIIRT.
-- Source equations are generated independently of the native normal model.
-- Only identity and set-truncation paths are generated: contexts, general
-- substitutions, products, application and the El/univ equation are absent.
open import PTSPrelude
open import Agda.Primitive using (lzero)
open import Cubical.Foundations.Prelude using
  (isProp; isContr; isProp→isSet; substRefl; toPathP)
open import Cubical.Foundations.HLevels using
  (hProp; isSetHProp; isPropΣ; isPropΠ; isPropΠ4; isSet→SquareP)
open import Cubical.Data.Sigma using (ΣPathP; Σ≡Prop)
import IdentitySubstitutionInterpretation as Point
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
    ty-id : ∀ {r} (A : Ty r) → sub A ≡ A
    setTy : ∀ {r} → isSet (Ty r)

  data Tm where
    univ : Nat → Tm
    sub : Tm → Tm
    tm-id : (t : Tm) → sub t ≡ t
    setTm-guarded : (t u : Tm) (p q : t ≡ u)
      → PathP (λ _ → tyOf t ≡ tyOf u)
          (λ i → tyOf (p i)) (λ i → tyOf (q i)) → p ≡ q

  subRanked X = fst X , sub (snd X)
  tyOf (univ i) = zero , U zero
  tyOf (sub t) = subRanked (tyOf t)
  tyOf (tm-id t i) = fst (tyOf t) , ty-id (snd (tyOf t)) i
  tyOf (setTm-guarded t u p q e i j) = e i j

  -- The truncation guard is derived outside the recursive signature,
  -- exactly as for Combinatory. It is not an extra semantic premise.
  rankedSet : isSet RankedTy
  rankedSet = isSetΣ isSetℕ (λ _ → setTy)

  setTm : isSet Tm
  setTm t u p q = setTm-guarded t u p q
    (rankedSet (tyOf t) (tyOf u) (cong tyOf p) (cong tyOf q))

record Model : Set₁ where
  field
    base : Point.Model
  open Point.Model base public
  field
    tySet : (r : Nat) → isSet (Ty r)
    tmSet : isSet Tm
    ty-id : ∀ {r} (A : Ty r) → subTy A ≡ A
    tm-id : (t : Tm) → subTm t ≡ t

module Graph (L : Model) where
  module S = Source
  open Model L

  -- Identity substitution is erased here. The operation laws below compare
  -- this representative with the actual semantic identity-substitution action.
  recTm : S.Tm → Tm
  recTm (S.univ r) = univ r
  recTm (S.sub t) = recTm t
  recTm (S.tm-id t i) = recTm t
  recTm (S.setTm-guarded t u p q e i j) = tmSet (recTm t) (recTm u)
    (cong recTm p) (cong recTm q) i j

  -- Each displayed fibre is proposition-valued, including on source paths.
  -- Its existence and unique semantic value are proved below, not fields.
  TyGraph : ∀ {r} → S.Ty r → Ty r → hProp lzero
  TyGraph (S.U r) B = (B ≡ universe r) , tySet zero B (universe r)
  TyGraph (S.sub A) B = TyGraph A B
  TyGraph (S.El r t p) B =
    (Σ (tyOf (recTm t) ≡ (zero , universe r)) (λ q → B ≡ El r (recTm t) q)) ,
    isPropΣ (rankedSet _ _) (λ q → tySet r B (El r (recTm t) q))
  TyGraph (S.ty-id A i) B = TyGraph A B
  TyGraph (S.setTy A B p q i j) C = isSetHProp (TyGraph A C) (TyGraph B C)
    (λ k → TyGraph (p k) C) (λ k → TyGraph (q k) C) i j

  Related : ∀ {r} → S.Ty r → Ty r → Set
  Related A B = fst (TyGraph A B)

  related-isProp : ∀ {r} (A : S.Ty r) (B : Ty r) → isProp (Related A B)
  related-isProp A B = snd (TyGraph A B)

  RankedGraph : S.RankedTy → RankedTy → Set
  RankedGraph (r , A) (s , B) = Σ (s ≡ r) (λ p → Related A (subst Ty p B))

  ranked-prop : (X : S.RankedTy) (Y : RankedTy) → isProp (RankedGraph X Y)
  ranked-prop (r , A) (s , B) = isPropΣ (isSetℕ s r)
    (λ p → related-isProp A (subst Ty p B))

  ranked-path : {r s : Nat} {A : Ty r} {B : Ty s}
    (p : r ≡ s) → subst Ty p A ≡ B → (r , A) ≡ (s , B)
  ranked-path p q = ΣPathP (p , toPathP q)

  ranked-refl : {r : Nat} (A : S.Ty r) (B : Ty r)
    → Related A B → RankedGraph (r , A) (r , B)
  ranked-refl A B p = refl , subst (Related A) (sym (substRefl {B = Ty} B)) p

  universe-unique : (r : Nat) (X : RankedTy)
    → RankedGraph (zero , S.U r) X → X ≡ (zero , universe r)
  universe-unique r (s , B) (p , q) = ranked-path p q

  graph-type : (t : S.Tm) → RankedGraph (S.tyOf t) (tyOf (recTm t))
  graph-type (S.univ r) = subst (RankedGraph (zero , S.U zero))
    (sym (univ-type r)) (ranked-refl (S.U zero) (universe zero) refl)
  graph-type (S.sub t) = graph-type t
  graph-type (S.tm-id t i) = graph-type t
  graph-type (S.setTm-guarded t u p q e i j) = isSet→SquareP
    (λ i j → isProp→isSet (ranked-prop
      (S.tyOf (S.setTm-guarded t u p q e i j)) (tyOf (recTm (S.setTm-guarded t u p q e i j)))))
    (λ k → graph-type (p k)) (λ k → graph-type (q k))
    (λ _ → graph-type t) (λ _ → graph-type u) i j

  graph-guard : (r : Nat) (t : S.Tm) → S.tyOf t ≡ (zero , S.U r)
    → tyOf (recTm t) ≡ (zero , universe r)
  graph-guard r t p = universe-unique r (tyOf (recTm t))
    (subst (λ X → RankedGraph X (tyOf (recTm t))) p (graph-type t))

  Total : ∀ {r} → S.Ty r → Set
  Total {r} A = Σ (Ty r) (Related A)

  total-set : ∀ {r} (A : S.Ty r) → isSet (Total A)
  total-set {r} A = isSetΣ (tySet r) (λ B → isProp→isSet (related-isProp A B))

  -- BEGINQUOTIENTTOTALITY
  totalTy : ∀ {r} (A : S.Ty r) → Total A
  totalTy (S.U r) = universe r , refl
  totalTy (S.sub A) = totalTy A
  totalTy (S.El r t p) = El r (recTm t) q , q , refl
    where q = graph-guard r t p
  totalTy (S.ty-id A i) = totalTy A
  totalTy (S.setTy A B p q i j) = isSet→SquareP
    (λ i j → total-set (S.setTy A B p q i j))
    (λ k → totalTy (p k)) (λ k → totalTy (q k))
    (λ _ → totalTy A) (λ _ → totalTy B) i j
  -- ENDQUOTIENTTOTALITY

  Unique : ∀ {r} → S.Ty r → Set
  Unique {r} A = (B C : Ty r) → Related A B → Related A C → B ≡ C

  unique-prop : ∀ {r} (A : S.Ty r) → isProp (Unique A)
  unique-prop {r} A = isPropΠ4 (λ B C _ _ → tySet r B C)

  uniqueTy : ∀ {r} (A : S.Ty r) → Unique A
  uniqueTy (S.U r) B C p q = p ∙ sym q
  uniqueTy (S.sub A) = uniqueTy A
  uniqueTy (S.El r t p) B C (q , e) (q′ , e′) = e
    ∙ cong (El r (recTm t)) (rankedSet _ _ q q′) ∙ sym e′
  uniqueTy (S.ty-id A i) = uniqueTy A
  uniqueTy (S.setTy A B p q i j) = isSet→SquareP
    (λ i j → isProp→isSet (unique-prop (S.setTy A B p q i j)))
    (λ k → uniqueTy (p k)) (λ k → uniqueTy (q k))
    (λ _ → uniqueTy A) (λ _ → uniqueTy B) i j

  -- BEGINQUOTIENTCONTRACTIBILITY
  total-contractible : ∀ {r} (A : S.Ty r) → isContr (Total A)
  total-contractible A = totalTy A , λ u → Σ≡Prop (related-isProp A)
    (uniqueTy A (fst (totalTy A)) (fst u) (snd (totalTy A)) (snd u))
  -- ENDQUOTIENTCONTRACTIBILITY

  recTy : ∀ {r} → S.Ty r → Ty r
  recTy A = fst (totalTy A)

  recRanked : S.RankedTy → RankedTy
  recRanked (r , A) = r , recTy A

  ranked-unique : (X : S.RankedTy) (Y Z : RankedTy)
    → RankedGraph X Y → RankedGraph X Z → Y ≡ Z
  ranked-unique (r , A) (s , B) (t , C) (p , g) (q , h) =
    ranked-path p refl ∙ cong (λ D → r , D) (uniqueTy A _ _ g h)
      ∙ sym (ranked-path q refl)

  recType : (t : S.Tm) → tyOf (recTm t) ≡ recRanked (S.tyOf t)
  recType t = ranked-unique (S.tyOf t) (tyOf (recTm t)) (recRanked (S.tyOf t))
    (graph-type t) (ranked-refl (snd (S.tyOf t)) (recTy (snd (S.tyOf t)))
      (snd (totalTy (snd (S.tyOf t)))))

  subTm-law : (t : S.Tm) → recTm (S.sub t) ≡ subTm (recTm t)
  subTm-law t = sym (tm-id (recTm t))

  subTy-law : ∀ {r} (A : S.Ty r) → recTy (S.sub A) ≡ subTy (recTy A)
  subTy-law A = sym (ty-id (recTy A))

  recGuard : (r : Nat) (t : S.Tm) → S.tyOf t ≡ (zero , S.U r)
    → tyOf (recTm t) ≡ (zero , universe r)
  recGuard r t p = recType t ∙ cong recRanked p

  El-law : (r : Nat) (t : S.Tm) (p : S.tyOf t ≡ (zero , S.U r))
    → recTy (S.El r t p) ≡ El r (recTm t) (recGuard r t p)
  El-law r t p = cong (El r (recTm t))
    (rankedSet _ _ (graph-guard r t p) (recGuard r t p))

  -- Point-operation preservation is propositional, not definitional.
  -- These squares identify the source identity paths with the native laws
  -- after the operation comparison; they assume no desired path equation.
  tm-id-coherence : (t : S.Tm)
    → cong recTm (S.tm-id t) ≡ subTm-law t ∙ tm-id (recTm t)
  tm-id-coherence t = tmSet (recTm t) (recTm t) _ _

  ty-id-coherence : ∀ {r} (A : S.Ty r)
    → cong recTy (S.ty-id A) ≡ subTy-law A ∙ ty-id (recTy A)
  ty-id-coherence {r} A = tySet r (recTy A) (recTy A) _ _

native : M.Con → Model
native Γ = record
  { base = Point.native Γ
  ; tySet = λ _ → F.nf-isSet
  ; tmSet = I.tm-isSet {Γ = M.context Γ}
  ; ty-id = λ A → M.ty-id {Γ} A
  ; tm-id = M.tm-id {Γ}
  }

module Interpret (Γ : M.Con) where
  open Graph (native Γ) public

  univ-code : (r : Nat) → I.body (recTm (Source.univ r)) ≡ Raw.U r
  univ-code r = refl

  sub-univ-code : (r : Nat) → I.body (recTm (Source.sub (Source.univ r))) ≡ Raw.U r
  sub-univ-code r = refl

  -- Here the source guard genuinely uses its type-identity path.
  decode-sub-code : (r : Nat) → F.term
    (recTy (Source.El zero (Source.sub (Source.univ r))
      (λ i → zero , Source.ty-id (Source.U zero) i))) ≡ Raw.U r
  decode-sub-code r = refl
