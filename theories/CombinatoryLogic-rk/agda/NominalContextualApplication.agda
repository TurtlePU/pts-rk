{-# OPTIONS --cubical --safe --guardedness #-}
module NominalContextualApplication where

-- Independent contextual source with universes, decoding, products and
-- guarded application. This fragment is not the full Combinatory source.
-- Contexts and substitutions are generated source syntax, not target values.
-- Source equations include substitution category laws/terminality, both
-- projection beta laws, pair reconstruction/composition, type and term actions,
-- universe substitution/decoding, product substitution and set truncation.
-- Application naturality and the combinator equations remain outside it.
open import PTSPrelude
open import Agda.Primitive using (lzero)
open import Cubical.Foundations.Prelude using
  (isProp; isContr; isProp→isSet; isProp→PathP; substRefl; toPathP; fromPathP)
open import Cubical.Foundations.HLevels using
  (hProp; isSetHProp; isPropΣ; isPropΠ4; isSet→SquareP; isSetΠ; TypeOfHLevel≡)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Sigma using (ΣPathP; Σ≡Prop)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁)
import DisplayedImages as Image
import NominalModel as Interface
import NominalModelApplication as Application
import SingletonImagePathsOpaque as SP

module Source where
  -- Con is a generated context (a dependent telescope).
  data Con : Set
  -- Sub Γ Δ assigns the declarations of Δ terms in source context Γ.
  data Sub : Con → Con → Set
  -- Ty Γ r is a type in Γ whose universe rank is r.
  data Ty : Con → Nat → Set
  -- Tm Γ is a term in Γ; tyOf recursively computes its ranked type.
  data Tm : Con → Set
  RankedTy : Con → Set
  RankedTy Γ = Σ Nat (Ty Γ)
  tyOf : ∀ {Γ} → Tm Γ → RankedTy Γ
  empty : Con
  ext : ∀ {r} (Γ : Con) → Ty Γ r → Con
  id : ∀ {Γ} → Sub Γ Γ
  subTy : ∀ {Γ Δ r} → Ty Δ r → Sub Γ Δ → Ty Γ r
  fstS : ∀ {Γ Δ r} {A : Ty Δ r} → Sub Γ (ext Δ A) → Sub Γ Δ
  subTm : ∀ {Γ Δ} → Tm Δ → Sub Γ Δ → Tm Γ
  sndS : ∀ {Γ Δ r} {A : Ty Δ r} → Sub Γ (ext Δ A) → Tm Γ
  sndType : ∀ {Γ Δ r} {A : Ty Δ r} (σ : Sub Γ (ext Δ A))
    → tyOf (sndS {Γ} {Δ} {r} {A} σ) ≡ (r , subTy A (fstS σ))
  U : ∀ {Γ} → Nat → Ty Γ zero
  univ : ∀ {Γ} → Nat → Tm Γ
  univType : ∀ {Γ} (r : Nat) → tyOf (univ {Γ} r) ≡ (zero , U zero)
  Pi : ∀ {Γ a b} (A : Ty Γ a) → Ty (ext Γ A) b → Ty Γ (max (suc a) b)
  lift : ∀ {Γ Δ a} (σ : Sub Γ Δ) (A : Ty Δ a)
    → Sub (ext Γ (subTy A σ)) (ext Δ A)
  compose : ∀ {Γ Δ Θ} → Sub Δ Θ → Sub Γ Δ → Sub Γ Θ
  liftType : ∀ {Γ Δ a} (σ : Sub Γ Δ) (A : Ty Δ a)
    → tyOf (sndS {A = subTy A σ} id)
      ≡ (a , subTy A (compose σ (fstS id)))
  single : ∀ {Γ a} (A : Ty Γ a) (x : Tm Γ)
    → tyOf x ≡ (a , subTy A id) → Sub Γ (ext Γ A)
  subRanked : ∀ {Γ Δ} → RankedTy Δ → Sub Γ Δ → RankedTy Γ
  subRanked X σ = fst X , subTy (snd X) σ

  data Con where
    empty′ : Con
    ext′ : ∀ {r} (Γ : Con) → Ty Γ r → Con
    setCon : isSet Con
  data Sub where
    id′ : ∀ {Γ} → Sub Γ Γ
    comp : ∀ {Γ Δ Θ} → Sub Δ Θ → Sub Γ Δ → Sub Γ Θ
    eps : ∀ {Γ} → Sub Γ empty
    pair : ∀ {Γ Δ r} {A : Ty Δ r} (σ : Sub Γ Δ) (t : Tm Γ)
      → tyOf t ≡ (r , subTy A σ) → Sub Γ (ext Δ A)
    fstS′ : ∀ {Γ Δ r} {A : Ty Δ r} → Sub Γ (ext Δ A) → Sub Γ Δ
    id-left : ∀ {Γ Δ} (σ : Sub Γ Δ) → comp id σ ≡ σ
    id-right : ∀ {Γ Δ} (σ : Sub Γ Δ) → comp σ id ≡ σ
    assoc : ∀ {Γ Δ Θ Ξ} (σ : Sub Θ Ξ) (τ : Sub Δ Θ) (ν : Sub Γ Δ)
      → comp (comp σ τ) ν ≡ comp σ (comp τ ν)
    eta-empty : ∀ {Γ} (σ : Sub Γ empty) → σ ≡ eps
    beta-fst : ∀ {Γ Δ r} {A : Ty Δ r} (σ : Sub Γ Δ) (t : Tm Γ)
      (p : tyOf t ≡ (r , subTy A σ))
      → fstS {Γ} {Δ} {r} {A} (pair {Γ} {Δ} {r} {A} σ t p) ≡ σ
    eta-pair : ∀ {Γ Δ r} {A : Ty Δ r} (σ : Sub Γ (ext Δ A))
      → pair {Γ} {Δ} {r} {A} (fstS σ) (sndS σ) (sndType σ) ≡ σ
    pair-comp : ∀ {Γ Δ Θ r} {A : Ty Θ r} (σ : Sub Δ Θ) (t : Tm Δ)
      (p : tyOf t ≡ (r , subTy A σ)) (τ : Sub Γ Δ)
      (q : tyOf (subTm t τ) ≡ (r , subTy A (comp σ τ)))
      → comp (pair {Δ} {Θ} {r} {A} σ t p) τ
        ≡ pair {Γ} {Θ} {r} {A} (comp σ τ) (subTm t τ) q
    setSub : ∀ {Γ Δ} → isSet (Sub Γ Δ)
  data Ty where
    U′ : ∀ {Γ} → Nat → Ty Γ zero
    subTy′ : ∀ {Γ Δ r} → Ty Δ r → Sub Γ Δ → Ty Γ r
    El : ∀ {Γ} (r : Nat) (t : Tm Γ) → tyOf t ≡ (zero , U r) → Ty Γ r
    U-sub : ∀ {Γ Δ} (r : Nat) (σ : Sub Γ Δ) → subTy (U r) σ ≡ U r
    ty-id : ∀ {Γ r} (A : Ty Γ r) → subTy A id ≡ A
    ty-comp : ∀ {Γ Δ Θ r} (A : Ty Θ r) (σ : Sub Δ Θ) (τ : Sub Γ Δ)
      → subTy {Γ} {Δ} {r} (subTy {Δ} {Θ} {r} A σ) τ
        ≡ subTy {Γ} {Θ} {r} A (comp {Γ} {Δ} {Θ} σ τ)
    El-sub : ∀ {Γ Δ} (r : Nat) (t : Tm Δ) (p : tyOf t ≡ (zero , U r))
      (σ : Sub Γ Δ) (q : tyOf (subTm t σ) ≡ (zero , U r))
      → subTy (El r t p) σ ≡ El r (subTm t σ) q
    El-univ : ∀ {Γ} (r : Nat) → El zero (univ {Γ} r) (univType r) ≡ U r
    Pi′ : ∀ {Γ a b} (A : Ty Γ a) → Ty (ext Γ A) b → Ty Γ (max (suc a) b)
    Pi-sub : ∀ {Γ Δ a b} (A : Ty Δ a) (B : Ty (ext Δ A) b) (σ : Sub Γ Δ)
      → subTy (Pi A B) σ ≡ Pi (subTy A σ) (subTy B (lift σ A))
    setTy : ∀ {Γ r} → isSet (Ty Γ r)
  data Tm where
    app′ : ∀ {Γ a b} (A : Ty Γ a) (B : Ty (ext Γ A) b) (f x : Tm Γ)
      → tyOf f ≡ (max (suc a) b , Pi A B)
      → tyOf x ≡ (a , subTy A id) → Tm Γ
    univ′ : ∀ {Γ} → Nat → Tm Γ
    subTm′ : ∀ {Γ Δ} → Tm Δ → Sub Γ Δ → Tm Γ
    sndS′ : ∀ {Γ Δ r} {A : Ty Δ r} → Sub Γ (ext Δ A) → Tm Γ
    univ-sub : ∀ {Γ Δ} (r : Nat) (σ : Sub Γ Δ)
      → subTm (univ r) σ ≡ univ r
    tm-id : ∀ {Γ} (t : Tm Γ) → subTm t id ≡ t
    tm-comp : ∀ {Γ Δ Θ} (t : Tm Θ) (σ : Sub Δ Θ) (τ : Sub Γ Δ)
      → subTm (subTm t σ) τ ≡ subTm t (comp σ τ)
    beta-snd : ∀ {Γ Δ r} {A : Ty Δ r} (σ : Sub Γ Δ) (t : Tm Γ)
      (p : tyOf t ≡ (r , subTy A σ))
      (q : (r , subTy A (fstS {Γ} {Δ} {r} {A}
        (pair {Γ} {Δ} {r} {A} σ t p))) ≡ tyOf t)
      → sndS {Γ} {Δ} {r} {A} (pair {Γ} {Δ} {r} {A} σ t p) ≡ t
    setTm-guarded : ∀ {Γ} (t u : Tm Γ) (p q : t ≡ u)
      → PathP (λ _ → tyOf t ≡ tyOf u)
        (λ i → tyOf (p i)) (λ i → tyOf (q i)) → p ≡ q
  empty = empty′
  ext = ext′
  id = id′
  subTy = subTy′
  fstS = fstS′
  sndS = sndS′
  subTm = subTm′
  U = U′
  univ = univ′
  Pi = Pi′
  compose = comp
  single A x p = pair id x p
  lift {a = a} σ A = pair (comp σ (fstS id)) (sndS id) (liftType σ A)
  tyOf (app′ {b = b} A B f x pf px) = b , subTy B (single A x px)
  tyOf (univ′ r) = zero , U zero
  tyOf (subTm′ t σ) = subRanked (tyOf t) σ
  tyOf (sndS′ {r = r} {A = A} σ) = r , subTy A (fstS σ)
  tyOf (univ-sub r σ i) = zero , U-sub zero σ i
  tyOf (tm-id t i) = fst (tyOf t) , ty-id (snd (tyOf t)) i
  tyOf (tm-comp t σ τ i) = fst (tyOf t) , ty-comp (snd (tyOf t)) σ τ i
  tyOf (beta-snd σ t p q i) = q i
  tyOf (setTm-guarded t u p q e i j) = e i j

  sndType σ = refl
  univType r = refl
  liftType {a = a} σ A = λ i → a , ty-comp A σ (fstS id) i

  rankedSet : ∀ {Γ} → isSet (RankedTy Γ)
  rankedSet = isSetΣ isSetℕ (λ _ → setTy)
  setTm : ∀ {Γ} → isSet (Tm Γ)
  setTm t u p q = setTm-guarded t u p q
    (rankedSet (tyOf t) (tyOf u) (cong tyOf p) (cong tyOf q))

  pair-comp-derived : ∀ {Γ Δ Θ r} {A : Ty Θ r} (σ : Sub Δ Θ) (t : Tm Δ)
    (p : tyOf t ≡ (r , subTy A σ)) (τ : Sub Γ Δ)
    → comp (pair {Δ} {Θ} {r} {A} σ t p) τ
      ≡ pair {Γ} {Θ} {r} {A} (comp σ τ) (subTm t τ)
        (cong (λ X → subRanked X τ) p ∙ (λ i → r , ty-comp A σ τ i))
  pair-comp-derived σ t p τ = pair-comp σ t p τ _

  El-sub-guard : ∀ {Γ Δ} (r : Nat) (t : Tm Δ)
    (p : tyOf t ≡ (zero , U r)) (σ : Sub Γ Δ)
    → tyOf (subTm t σ) ≡ (zero , U r)
  El-sub-guard r t p σ = cong (λ X → subRanked X σ) p
    ∙ (λ i → zero , U-sub r σ i)

  El-sub-derived : ∀ {Γ Δ} (r : Nat) (t : Tm Δ)
    (p : tyOf t ≡ (zero , U r)) (σ : Sub Γ Δ)
    → subTy (El r t p) σ ≡ El r (subTm t σ) (El-sub-guard r t p σ)
  El-sub-derived r t p σ = El-sub r t p σ _

  -- BEGINCONTEXTUALBETASND
  beta-snd-derived : ∀ {Γ Δ r} {A : Ty Δ r} (σ : Sub Γ Δ) (t : Tm Γ)
    (p : tyOf t ≡ (r , subTy A σ))
    → sndS {Γ} {Δ} {r} {A} (pair {Γ} {Δ} {r} {A} σ t p) ≡ t
  beta-snd-derived {Γ} {Δ} {r} {A} σ t p = beta-snd σ t p
    ((λ i → r , subTy A (beta-fst {Γ} {Δ} {r} {A} σ t p i)) ∙ sym p)
  -- ENDCONTEXTUALBETASND

module S = Source

module ModelInterpret (model : Interface.Model) where
  module M = Interface.Model model
  module C = Interface.Model model
  module L = Interface.Model model

  ranked-path : {Γ : M.Con} {r s : Nat} {A : M.Ty Γ r} {B : M.Ty Γ s}
    (p : r ≡ s) → subst (M.Ty Γ) p A ≡ B → (r , A) ≡ (s , B)
  ranked-path p q = ΣPathP (p , toPathP q)


  abstract
    native-ty-id : {Γ : M.Con} {r : Nat} (A : M.Ty Γ r)
      → M.subTy {Γ} {Γ} A (M.id {Γ}) ≡ A
    native-ty-id {Γ} {r} = M.ty-id {Γ} {r}



  ranked-pack : {Γ : M.Con} {r : Nat} (R : M.Ty Γ r → hProp lzero)
    (B : M.Ty Γ r) → fst (R B)
    → Σ (r ≡ r) (λ p → fst (R (subst (M.Ty Γ) p B)))
  ranked-pack {Γ} R B p = refl ,
    subst (λ C → fst (R C)) (sym (substRefl {B = M.Ty Γ} B)) p

  functional-prop : {A : Set} → isSet A → (R : A → hProp lzero)
    → isProp (Image.Functional R)
  functional-prop setA R = isPropΠ4 (λ a b _ _ → setA a b)

  abstract
    image-functional : {B A : Set} (setB : isSet B)
      (R : A → hProp lzero) (f : A → B)
      → Image.Functional R → Image.Functional (Image.Image R f)
    image-functional = Image.image-functional

  RankedFiber : {Γ : M.Con} {r : Nat} → (M.Ty Γ r → hProp lzero)
    → M.RankedTy Γ → Set
  RankedFiber {Γ} {r} R (s , B) = Σ (s ≡ r) (λ p → fst (R (subst (M.Ty Γ) p B)))

  abstract
    native-univ-member : {Γ : M.Con} (r : Nat)
      → RankedFiber (Image.Singleton M.ty-isSet (M.universe {Γ} zero))
        (M.tyOf {Γ} (M.univ {Γ} r))
    native-univ-member {Γ} r = subst
      (RankedFiber (Image.Singleton M.ty-isSet (M.universe {Γ} zero)))
      (sym (M.univ-type {Γ} r))
      (ranked-pack (Image.Singleton M.ty-isSet (M.universe {Γ} zero))
        (M.universe {Γ} zero) refl)

  abstract
    DecodeGraph : {Γ : M.Con} (r : Nat) (t : M.Tm Γ) → M.Ty Γ r → hProp lzero
    DecodeGraph {Γ} r t B =
      (Σ (M.tyOf {Γ} t ≡ (zero , M.universe {Γ} r))
        (λ q → B ≡ M.El {Γ} r t q)) ,
      isPropΣ (M.rankedSet {Γ} _ _) (λ q → M.ty-isSet _ _)
  
    decode-member : {Γ : M.Con} (r : Nat) (t : M.Tm Γ)
      (q : M.tyOf {Γ} t ≡ (zero , M.universe {Γ} r))
      → fst (DecodeGraph {Γ} r t (M.El {Γ} r t q))
    decode-member {Γ} r t q = q , refl

  singleton-member-guard : {Γ : M.Con} {r : Nat} (D : M.Ty Γ r) (X : M.RankedTy Γ)
    → RankedFiber (Image.Singleton M.ty-isSet D) X → X ≡ (r , D)
  singleton-member-guard {Γ} {r} D (s , B) (q , e) = ranked-path {Γ} {s} {r} {B} {D} q e

  universe-member-guard : {Γ : M.Con} (r : Nat) (X : M.RankedTy Γ)
    → RankedFiber (Image.Singleton M.ty-isSet (M.universe {Γ} r)) X
    → X ≡ (zero , M.universe {Γ} r)
  universe-member-guard {Γ} r (s , B) (q , e) = ranked-path {Γ} q e

  -- Precisely the guard obtained by the source interpreter on a universe.
  native-univ-guard : {Γ : M.Con} (r : Nat)
    → M.tyOf {Γ} (M.univ {Γ} r) ≡ (zero , M.universe {Γ} zero)
  native-univ-guard {Γ} r = universe-member-guard {Γ} zero (M.tyOf {Γ} (M.univ {Γ} r))
    (transport refl (transport refl (native-univ-member {Γ} r)))

  abstract
    decode-singleton : {Γ : M.Con} (r : Nat) (t : M.Tm Γ)
      (p : M.tyOf {Γ} t ≡ (zero , M.universe {Γ} r)) (B : M.Ty Γ r)
      → DecodeGraph {Γ} r t B ≡ Image.Singleton M.ty-isSet (M.El {Γ} r t p) B
    decode-singleton {Γ} r t p B = TypeOfHLevel≡ 1
      (hPropExt (snd (DecodeGraph {Γ} r t B)) (M.ty-isSet _ _)
        (λ { (q , e) → e ∙ cong (M.El {Γ} r t) (M.rankedSet {Γ} _ _ q p) })
        (λ e → p , e))

    decode-universe : {Γ : M.Con} (r : Nat)
      (q : M.tyOf {Γ} (M.univ {Γ} r) ≡ (zero , M.universe {Γ} zero))
      → M.El {Γ} zero (M.univ {Γ} r) q ≡ M.universe {Γ} r
    decode-universe {Γ} r q = cong (M.El {Γ} zero (M.univ {Γ} r))
      (M.rankedSet {Γ} _ _ q (M.univ-type {Γ} r)) ∙ M.El-univ {Γ} r

    decode-universe-graph : {Γ : M.Con} (r : Nat) (B : M.Ty Γ zero)
      → DecodeGraph {Γ} zero (M.univ {Γ} r) B
        ≡ Image.Singleton M.ty-isSet (M.universe {Γ} r) B
    decode-universe-graph {Γ} r B = TypeOfHLevel≡ 1
      (hPropExt (snd (DecodeGraph {Γ} zero (M.univ {Γ} r) B)) (M.ty-isSet _ _)
        (λ { (q , e) → e ∙ decode-universe {Γ} r q })
        (λ e → native-univ-guard {Γ} r , e ∙ sym (decode-universe {Γ} r (native-univ-guard {Γ} r))))

    decode-functional : {Γ : M.Con} (r : Nat) (t : M.Tm Γ)
      → Image.Functional (DecodeGraph {Γ} r t)
    decode-functional {Γ} r t B C (q , e) (q′ , e′) = e
      ∙ cong (M.El {Γ} r t) (M.rankedSet {Γ} _ _ q q′) ∙ sym e′

  abstract
    decode-universe-total : {Γ : M.Con} (r : Nat)
      (q : M.tyOf {Γ} (M.univ {Γ} r) ≡ (zero , M.universe {Γ} zero))
      → PathP (λ i → Σ (M.Ty Γ zero) (λ B → fst (decode-universe-graph {Γ} r B i)))
          (M.El {Γ} zero (M.univ {Γ} r) q , decode-member {Γ} zero (M.univ {Γ} r) q)
          (M.universe {Γ} r , refl)
    decode-universe-total {Γ} r q i = value i ,
      isProp→PathP (λ j → snd (decode-universe-graph {Γ} r (value j) j))
        (q , refl) refl i
      where
      value : M.El {Γ} zero (M.univ {Γ} r) q ≡ M.universe {Γ} r
      value = decode-universe {Γ} r q

    decode-universe-functional : {Γ : M.Con} (r : Nat)
      → PathP (λ i → Image.Functional (λ B → decode-universe-graph {Γ} r B i))
        (decode-functional {Γ} zero (M.univ {Γ} r)) (λ B C p q → p ∙ sym q)
    decode-universe-functional {Γ} r = isProp→PathP
      (λ i → functional-prop M.ty-isSet (λ B → decode-universe-graph {Γ} r B i))
      (decode-functional {Γ} zero (M.univ {Γ} r)) (λ B C p q → p ∙ sym q)

  -- The carried relation has no source-classifier index.
  Relation : M.Con → Set₁
  Relation Γ = Σ Nat (λ r → M.Ty Γ r → hProp lzero)

  relation-set : {Γ : M.Con} → isSet (Relation Γ)
  relation-set = isSetΣ isSetℕ (λ _ → isSetΠ (λ _ → isSetHProp))

  -- Hide endpoint extraction from the source mutual recursion: p is an
  -- already interpreted path, and this construction is purely semantic.
  follow : {Γ : M.Con} (p : I → Relation Γ) {R : Relation Γ}
    → R ≡ p i1 → I → Relation Γ
  follow p e i = ((λ j → p j) ∙ sym e) i

  follow-coherence : {Γ : M.Con} (p : I → Relation Γ) {R : Relation Γ}
    (e : R ≡ p i1)
    → PathP (λ i → follow p e i ≡ p i) refl e
  follow-coherence p e = isProp→PathP
    (λ i → relation-set (follow p e i) (p i)) refl e

  RelFiber : {Γ : M.Con} → Relation Γ → M.RankedTy Γ → Set
  RelFiber R = RankedFiber (snd R)

  rel-fibre-prop : {Γ : M.Con} (R : Relation Γ) (Y : M.RankedTy Γ)
    → isProp (RelFiber R Y)
  rel-fibre-prop {Γ} (r , R) (s , B) =
    isPropΣ (isSetℕ s r) (λ p → snd (R (subst (M.Ty Γ) p B)))

  abstract

    native-beta-fst : {Γ Δ : M.Con} {r : Nat} {A : M.Ty Δ r}
      (σ : M.Sub Γ Δ) (t : M.Tm Γ)
      (p : M.tyOf {Γ} t ≡ (r , M.subTy {Γ} {Δ} A σ))
      → C.fstS {Γ} {Δ} {r} {A} (C.pair {Γ} {Δ} {r} {A} σ t p) ≡ σ
    native-beta-fst {Γ} {Δ} {r} {A} σ t p =
      C.beta-fst {Γ} {Δ} {r} {A} σ t p

    native-eta-pair : {Γ Δ : M.Con} {r : Nat} {A : M.Ty Δ r}
      (σ : M.Sub Γ (M.ext Δ A))
      (p : M.tyOf {Γ} (C.sndS {Γ} {Δ} {A = A} σ)
        ≡ (r , M.subTy {Γ} {Δ} A (C.fstS {Γ} {Δ} {A = A} σ)))
      → C.pair {Γ} {Δ} {A = A} (C.fstS {Γ} {Δ} {A = A} σ)
          (C.sndS {Γ} {Δ} {A = A} σ) p ≡ σ
    native-eta-pair {Γ} {Δ} {A = A} σ p =
      C.pair-guard-independent {Γ} {Δ} {A = A}
        (C.fstS {Γ} {Δ} {A = A} σ) (C.sndS {Γ} {Δ} {A = A} σ)
        p (C.sndType {Γ} {Δ} {A = A} σ) ∙ C.eta-pair {Γ} {Δ} {A = A} σ

    native-beta-snd : {Γ Δ : M.Con} {r : Nat} {A : M.Ty Δ r}
      (σ : M.Sub Γ Δ) (t : M.Tm Γ)
      (p : M.tyOf {Γ} t ≡ (r , M.subTy {Γ} {Δ} A σ))
      → C.sndS {Γ} {Δ} {r} {A} (C.pair {Γ} {Δ} {r} {A} σ t p) ≡ t
    native-beta-snd {Γ} {Δ} {r} {A} σ t p =
      C.beta-snd {Γ} {Δ} {r} {A} σ t p

  -- Ordinary semantic operations/laws, not hypotheses about the interpreter.
  -- The actual native instance is constructed below.
  record TypeAction (Ctx : Set) (Sub : Ctx → Ctx → Set)
    (Ty : Ctx → Nat → Set)
    (subTy : {Γ Δ : Ctx} {r : Nat} → Ty Δ r → Sub Γ Δ → Ty Γ r)
    (compose : {Γ Δ Θ : Ctx} → Sub Δ Θ → Sub Γ Δ → Sub Γ Θ)
    : Set where
    field
      type-compose : {Γ Δ Θ : Ctx} {r : Nat}
        (A : Ty Θ r) (σ : Sub Δ Θ) (τ : Sub Γ Δ)
        → subTy {Γ} {Δ} {r} (subTy {Δ} {Θ} {r} A σ) τ
          ≡ subTy {Γ} {Θ} {r} A (compose {Γ} {Δ} {Θ} σ τ)

  record TermAction (Ctx : Set) (Sub : Ctx → Ctx → Set)
    (Ty : Ctx → Nat → Set) (Tm : Ctx → Set)
    (tyOf : {Γ : Ctx} → Tm Γ → Σ Nat (Ty Γ))
    (subTy : {Γ Δ : Ctx} {r : Nat} → Ty Δ r → Sub Γ Δ → Ty Γ r)
    (subTm : {Γ Δ : Ctx} → Tm Δ → Sub Γ Δ → Tm Γ)
    (univ : {Γ : Ctx} → Nat → Tm Γ)
    (id : {Γ : Ctx} → Sub Γ Γ)
    (compose : {Γ Δ Θ : Ctx} → Sub Δ Θ → Sub Γ Δ → Sub Γ Θ) : Set where
    subRanked : {Γ Δ : Ctx} → Σ Nat (Ty Δ) → Sub Γ Δ → Σ Nat (Ty Γ)
    subRanked {Γ} {Δ} (r , A) σ = r , subTy {Γ} {Δ} {r} A σ
    field
      type-sub : {Γ Δ : Ctx} (t : Tm Δ) (σ : Sub Γ Δ)
        → tyOf {Γ} (subTm {Γ} {Δ} t σ) ≡ subRanked {Γ} {Δ} (tyOf {Δ} t) σ
      univ-sub : {Γ Δ : Ctx} (σ : Sub Γ Δ) (r : Nat)
        → subTm {Γ} {Δ} (univ {Δ} r) σ ≡ univ {Γ} r
      term-id : {Γ : Ctx} (t : Tm Γ) → subTm {Γ} {Γ} t (id {Γ}) ≡ t

      term-compose : {Γ Δ Θ : Ctx} (t : Tm Θ) (σ : Sub Δ Θ) (τ : Sub Γ Δ)
        → subTm {Γ} {Δ} (subTm {Δ} {Θ} t σ) τ
          ≡ subTm {Γ} {Θ} t (compose {Γ} {Δ} {Θ} σ τ)

  record PairAction (Ctx : Set) (Sub : Ctx → Ctx → Set)
    (Ty : Ctx → Nat → Set) (Tm : Ctx → Set)
    (ext : {r : Nat} (Γ : Ctx) → Ty Γ r → Ctx)
    (tyOf : {Γ : Ctx} → Tm Γ → Σ Nat (Ty Γ))
    (subTy : {Γ Δ : Ctx} {r : Nat} → Ty Δ r → Sub Γ Δ → Ty Γ r)
    (subTm : {Γ Δ : Ctx} → Tm Δ → Sub Γ Δ → Tm Γ)
    (compose : {Γ Δ Θ : Ctx} → Sub Δ Θ → Sub Γ Δ → Sub Γ Θ)
    (pair : {Γ Δ : Ctx} {r : Nat} {A : Ty Δ r} (σ : Sub Γ Δ) (t : Tm Γ)
      → tyOf {Γ} t ≡ (r , subTy {Γ} {Δ} A σ) → Sub Γ (ext Δ A)) : Set where
    field
      pair-compose : {Γ Δ Θ : Ctx} {r : Nat} {A : Ty Θ r}
        (σ : Sub Δ Θ) (t : Tm Δ) (p : tyOf {Δ} t ≡ (r , subTy {Δ} {Θ} A σ))
        (τ : Sub Γ Δ)
        (q : tyOf {Γ} (subTm {Γ} {Δ} t τ)
          ≡ (r , subTy {Γ} {Θ} A (compose {Γ} {Δ} {Θ} σ τ)))
        → compose {Γ} {Δ} {ext Θ A} (pair {Δ} {Θ} {r} {A} σ t p) τ
          ≡ pair {Γ} {Θ} {r} {A} (compose {Γ} {Δ} {Θ} σ τ) (subTm {Γ} {Δ} t τ) q

  record Composition : Set where
    field
      compose : {Γ Δ Θ : M.Con} → M.Sub Δ Θ → M.Sub Γ Δ → M.Sub Γ Θ
      left : {Γ Δ : M.Con} (σ : M.Sub Γ Δ)
        → compose {Γ} {Δ} {Δ} (M.id {Δ}) σ ≡ σ
      right : {Γ Δ : M.Con} (σ : M.Sub Γ Δ)
        → compose {Γ} {Γ} {Δ} σ (M.id {Γ}) ≡ σ
      assoc : {Γ Δ Θ Ξ : M.Con}
        (σ : M.Sub Θ Ξ) (τ : M.Sub Δ Θ) (ν : M.Sub Γ Δ)
        → compose {Γ} {Δ} {Ξ} (compose {Δ} {Θ} {Ξ} σ τ) ν
          ≡ compose {Γ} {Θ} {Ξ} σ (compose {Γ} {Δ} {Θ} τ ν)

      reindex : {Γ Δ : M.Con} {r : Nat} → M.Ty Δ r → M.Sub Γ Δ → M.Ty Γ r
      reindex-native : {Γ Δ : M.Con} {r : Nat} (A : M.Ty Δ r) (σ : M.Sub Γ Δ)
        → reindex {Γ} {Δ} {r} A σ ≡ M.subTy {Γ} {Δ} {r} A σ
      action : TypeAction M.Con M.Sub M.Ty reindex compose
      reindexTm : {Γ Δ : M.Con} → M.Tm Δ → M.Sub Γ Δ → M.Tm Γ
      terms : TermAction M.Con M.Sub M.Ty M.Tm
        (λ {Γ} t → M.tyOf {Γ} t)
        (λ {Γ} {Δ} {r} A σ → reindex {Γ} {Δ} {r} A σ)
        (λ {Γ} {Δ} t σ → reindexTm {Γ} {Δ} t σ)
        (λ {Γ} r → M.univ {Γ} r) (λ {Γ} → M.id {Γ}) compose

      decode-sub : {Γ Δ : M.Con} (r : Nat) (t : M.Tm Δ)
        (p : M.tyOf {Δ} t ≡ (zero , M.universe {Δ} r)) (σ : M.Sub Γ Δ)
        (q : M.tyOf {Γ} (reindexTm {Γ} {Δ} t σ) ≡ (zero , M.universe {Γ} r))
        → reindex {Γ} {Δ} (M.El {Δ} r t p) σ
          ≡ M.El {Γ} r (reindexTm {Γ} {Δ} t σ) q

      products : {Γ Δ : M.Con} {a b : Nat} (A : M.Ty Δ a) (B : M.Ty (M.ext Δ A) b) (σ : M.Sub Γ Δ)
        (T : M.Ty Γ a) → reindex {Γ} {Δ} A σ ≡ T
        → (base : M.Sub (M.ext Γ T) Δ) (fresh : M.Tm (M.ext Γ T))
        → base ≡ compose {M.ext Γ T} {Γ} {Δ} σ (C.fstS {M.ext Γ T} {Γ} {a} {T} (M.id {M.ext Γ T}))
        → fresh ≡ C.sndS {M.ext Γ T} {Γ} {a} {T} (M.id {M.ext Γ T})
        → (p : M.tyOf {M.ext Γ T} fresh ≡ (a , M.subTy {M.ext Γ T} {Δ} A base))
        → reindex {Γ} {Δ} (M.Pi {Δ} A B) σ
          ≡ M.Pi {Γ} T (reindex {M.ext Γ T} {M.ext Δ A} B (C.pair {M.ext Γ T} {Δ} {a} {A} base fresh p))


      pairs : PairAction M.Con M.Sub M.Ty M.Tm (λ {r} Γ A → M.ext Γ {r} A)
        (λ {Γ} t → M.tyOf {Γ} t) (λ {Γ} {Δ} A σ → M.subTy {Γ} {Δ} A σ)
        (λ {Γ} {Δ} t σ → reindexTm {Γ} {Δ} t σ) compose
        (λ {Γ} {Δ} {r} {A} σ t p → C.pair {Γ} {Δ} {r} {A} σ t p)

    open TypeAction action public
    open PairAction pairs public

  standard : Composition
  standard = record
    { compose = M.comp
    ; left = M.id-left
    ; right = M.id-right
    ; assoc = M.assoc
    ; reindex = M.subTy
    ; reindex-native = λ _ _ → refl
    ; reindexTm = M.subTm
    ; terms = record
        { type-sub = M.type-sub
        ; univ-sub = M.univ-sub
        ; term-id = M.tm-id
        ; term-compose = M.tm-comp }
    ; decode-sub = λ r t p σ q → M.El-sub σ r t p q
    ; products = M.product-sub
    ; pairs = record { pair-compose = M.pair-comp-with-guard }
    ; action = record { type-compose = M.ty-comp }
    }

  -- Displayed graph totality, uniqueness and preservation are proved here.
  module Graph (composition : Composition) where
    module O = Composition composition

    action-ranked : {Γ Δ : M.Con} → M.RankedTy Δ → M.Sub Γ Δ → M.RankedTy Γ
    action-ranked {Γ} {Δ} (r , A) σ = r , O.reindex {Γ} {Δ} {r} A σ

    action-ranked-native : {Γ Δ : M.Con} (X : M.RankedTy Δ) (σ : M.Sub Γ Δ)
      → action-ranked {Γ} {Δ} X σ ≡ M.subRanked {Γ} {Δ} X σ
    action-ranked-native {Γ} {Δ} (r , A) σ =
      cong (λ B → r , B) (O.reindex-native {Γ} {Δ} {r} A σ)

    action-relation : {Γ Δ : M.Con} → Relation Δ → M.Sub Γ Δ → Relation Γ
    action-relation {Γ} {Δ} R σ = fst R ,
      Image.Image (snd R) (λ A → O.reindex {Γ} {Δ} A σ)

    abstract
      action-tm-id : {Γ : M.Con} (t : M.Tm Γ)
        → O.reindexTm {Γ} {Γ} t (M.id {Γ}) ≡ t
      action-tm-id {Γ} t = TermAction.term-id O.terms {Γ} t

      action-tm-comp : {Γ Δ Θ : M.Con} (t : M.Tm Θ)
        (σ : M.Sub Δ Θ) (τ : M.Sub Γ Δ)
        → O.reindexTm {Γ} {Δ} (O.reindexTm {Δ} {Θ} t σ) τ
          ≡ O.reindexTm {Γ} {Θ} t (O.compose {Γ} {Δ} {Θ} σ τ)
      action-tm-comp {Γ} {Δ} {Θ} t σ τ =
        TermAction.term-compose O.terms {Γ} {Δ} {Θ} t σ τ

      action-univ-sub : {Γ Δ : M.Con} (σ : M.Sub Γ Δ) (r : Nat)
        → O.reindexTm {Γ} {Δ} (M.univ {Δ} r) σ ≡ M.univ {Γ} r
      action-univ-sub {Γ} {Δ} σ r = TermAction.univ-sub O.terms {Γ} {Δ} σ r

      action-member : {Γ Δ : M.Con} (R : Relation Δ) (t : M.Tm Δ)
        (σ : M.Sub Γ Δ) → RelFiber R (M.tyOf {Δ} t)
        → RelFiber (action-relation {Γ} {Δ} R σ)
          (M.tyOf {Γ} (O.reindexTm {Γ} {Δ} t σ))
      action-member {Γ} {Δ} (r , R) t σ witness =
        image (M.tyOf {Δ} t) (M.tyOf {Γ} (O.reindexTm {Γ} {Δ} t σ))
          (TermAction.type-sub O.terms {Γ} {Δ} t σ) witness
        where
        image : (Y : M.RankedTy Δ) (Z : M.RankedTy Γ)
          → Z ≡ action-ranked {Γ} {Δ} Y σ
          → RankedFiber R Y
          → RankedFiber (Image.Image R (λ A → O.reindex {Γ} {Δ} A σ)) Z
        image (s , B) Z e (p , q) = cong fst value ,
          ∣ subst (M.Ty Δ) p B , q , fromPathP (λ i → snd (value i)) ∣₁
          where
          value : Z ≡ (r , O.reindex {Γ} {Δ} (subst (M.Ty Δ) p B) σ)
          value = e ∙ cong (λ X → action-ranked {Γ} {Δ} X σ)
            (ranked-path {Γ = Δ} {r = s} {s = r} {A = B}
              {B = subst (M.Ty Δ) p B} p refl)

      action-id : {Γ : M.Con} {r : Nat} (A : M.Ty Γ r)
        → O.reindex {Γ} {Γ} A (M.id {Γ}) ≡ A
      action-id {Γ} A = O.reindex-native {Γ} {Γ} A (M.id {Γ})
        ∙ native-ty-id {Γ} A

      action-universe : {Γ Δ : M.Con} (σ : M.Sub Γ Δ) (r : Nat)
        → O.reindex {Γ} {Δ} (M.universe {Δ} r) σ ≡ M.universe {Γ} r
      action-universe {Γ} {Δ} σ r =
        O.reindex-native {Γ} {Δ} (M.universe {Δ} r) σ ∙ L.U-sub {Γ} {Δ} σ r

      action-identity-image : {Γ : M.Con} {r : Nat}
        (R : M.Ty Γ r → hProp lzero) (B : M.Ty Γ r)
        → Image.Image R (λ A → O.reindex {Γ} {Γ} A (M.id {Γ})) B ≡ R B
      action-identity-image {Γ} R B = Image.image-cong R
        (λ A → O.reindex {Γ} {Γ} A (M.id {Γ})) (λ A → A) (action-id {Γ}) B
        ∙ Image.image-id R B

      action-universe-image : {Γ Δ : M.Con} (σ : M.Sub Γ Δ) (r : Nat)
        (B : M.Ty Γ zero)
        → Image.Image (Image.Singleton M.ty-isSet (M.universe {Δ} r))
            (λ C → O.reindex {Γ} {Δ} C σ) B
          ≡ Image.Singleton M.ty-isSet (M.universe {Γ} r) B
      action-universe-image {Γ} {Δ} σ r B =
        Image.image-singleton M.ty-isSet M.ty-isSet
          (λ C → O.reindex {Γ} {Δ} C σ) (M.universe {Δ} r) B
        ∙ cong (λ C → Image.Singleton M.ty-isSet C B) (action-universe {Γ} {Δ} σ r)

      action-decode-guard : {Γ Δ : M.Con} (r : Nat) (t : M.Tm Δ)
        (p : M.tyOf {Δ} t ≡ (zero , M.universe {Δ} r)) (σ : M.Sub Γ Δ)
        → M.tyOf {Γ} (O.reindexTm {Γ} {Δ} t σ) ≡ (zero , M.universe {Γ} r)
      action-decode-guard {Γ} {Δ} r t p σ = TermAction.type-sub O.terms {Γ} {Δ} t σ
        ∙ cong (λ X → action-ranked {Γ} {Δ} X σ) p
        ∙ (λ i → zero , action-universe {Γ} {Δ} σ r i)

      action-decode-image : {Γ Δ : M.Con} (r : Nat) (t : M.Tm Δ)
        (p : M.tyOf {Δ} t ≡ (zero , M.universe {Δ} r)) (σ : M.Sub Γ Δ)
        (B : M.Ty Γ r)
        → Image.Image (DecodeGraph {Δ} r t) (λ A → O.reindex {Γ} {Δ} A σ) B
          ≡ DecodeGraph {Γ} r (O.reindexTm {Γ} {Δ} t σ) B
      action-decode-image {Γ} {Δ} r t p σ B =
        cong (λ R → Image.Image R (λ A → O.reindex {Γ} {Δ} A σ) B)
          (funExt (decode-singleton {Δ} r t p))
        ∙ Image.image-singleton M.ty-isSet M.ty-isSet
          (λ A → O.reindex {Γ} {Δ} A σ) (M.El {Δ} r t p) B
        ∙ cong (λ A → Image.Singleton M.ty-isSet A B)
          (O.decode-sub {Γ} {Δ} r t p σ q)
        ∙ sym (decode-singleton {Γ} r (O.reindexTm {Γ} {Δ} t σ) q B)
        where
        q : M.tyOf {Γ} (O.reindexTm {Γ} {Δ} t σ) ≡ (zero , M.universe {Γ} r)
        q = action-decode-guard {Γ} {Δ} r t p σ

      action-decode-total : {Γ Δ : M.Con} (r : Nat) (t : M.Tm Δ)
        (p : M.tyOf {Δ} t ≡ (zero , M.universe {Δ} r)) (σ : M.Sub Γ Δ)
        (q : M.tyOf {Γ} (O.reindexTm {Γ} {Δ} t σ) ≡ (zero , M.universe {Γ} r))
        → PathP (λ i → Σ (M.Ty Γ r) (λ B → fst (action-decode-image {Γ} {Δ} r t p σ B i)))
          (O.reindex {Γ} {Δ} (M.El {Δ} r t p) σ ,
            ∣ M.El {Δ} r t p , decode-member {Δ} r t p , refl ∣₁)
          (M.El {Γ} r (O.reindexTm {Γ} {Δ} t σ) q ,
            decode-member {Γ} r (O.reindexTm {Γ} {Δ} t σ) q)
      action-decode-total {Γ} {Δ} r t p σ q i = value i ,
        isProp→PathP (λ j → snd (action-decode-image {Γ} {Δ} r t p σ (value j) j))
          ∣ M.El {Δ} r t p , decode-member {Δ} r t p , refl ∣₁
          (decode-member {Γ} r (O.reindexTm {Γ} {Δ} t σ) q) i
        where
        value : O.reindex {Γ} {Δ} (M.El {Δ} r t p) σ
          ≡ M.El {Γ} r (O.reindexTm {Γ} {Δ} t σ) q
        value = O.decode-sub {Γ} {Δ} r t p σ q

      action-decode-functional : {Γ Δ : M.Con} (r : Nat) (t : M.Tm Δ)
        (p : M.tyOf {Δ} t ≡ (zero , M.universe {Δ} r)) (σ : M.Sub Γ Δ)
        → PathP (λ i → Image.Functional (λ B → action-decode-image {Γ} {Δ} r t p σ B i))
          (image-functional M.ty-isSet (DecodeGraph {Δ} r t)
            (λ A → O.reindex {Γ} {Δ} A σ) (decode-functional {Δ} r t))
          (decode-functional {Γ} r (O.reindexTm {Γ} {Δ} t σ))
      action-decode-functional {Γ} {Δ} r t p σ = isProp→PathP
        (λ i → functional-prop M.ty-isSet (λ B → action-decode-image {Γ} {Δ} r t p σ B i))
        (image-functional M.ty-isSet (DecodeGraph {Δ} r t)
          (λ A → O.reindex {Γ} {Δ} A σ) (decode-functional {Δ} r t))
        (decode-functional {Γ} r (O.reindexTm {Γ} {Δ} t σ))

      action-variable-graph : {Γ Δ : M.Con} {r : Nat} (D : M.Ty Δ r)
        (R : M.Ty Δ r → hProp lzero) (witness : fst (R D))
        (σ : M.Sub Γ (M.ext Δ D))
        → RankedFiber (Image.Image R
            (λ B → O.reindex {Γ} {Δ} B (C.fstS {Γ} {Δ} {A = D} σ)))
          (M.tyOf {Γ} (C.sndS {Γ} {Δ} {A = D} σ))
      action-variable-graph {Γ} {Δ} {r} D R witness σ =
        subst (RankedFiber (Image.Image R
          (λ B → O.reindex {Γ} {Δ} B (C.fstS {Γ} {Δ} {A = D} σ))))
          (sym (C.sndType {Γ} {Δ} {A = D} σ
            ∙ cong (λ B → r , B) (sym (O.reindex-native {Γ} {Δ} D
              (C.fstS {Γ} {Δ} {A = D} σ)))))
          (ranked-pack {Γ} {r} (Image.Image R
            (λ B → O.reindex {Γ} {Δ} B (C.fstS {Γ} {Δ} {A = D} σ)))
            (O.reindex {Γ} {Δ} D (C.fstS {Γ} {Δ} {A = D} σ))
            ∣ D , witness , refl ∣₁)

    abstract
      universe-member-path : {Γ Δ : M.Con} (σ : M.Sub Γ Δ) (r : Nat)
        → PathP (λ i → RelFiber
            (zero , (λ B → action-universe-image {Γ} {Δ} σ zero B i))
            (M.tyOf {Γ} (action-univ-sub {Γ} {Δ} σ r i)))
          (action-member {Γ} {Δ}
            (zero , Image.Singleton M.ty-isSet (M.universe {Δ} zero))
            (M.univ {Δ} r) σ (native-univ-member {Δ} r))
          (native-univ-member {Γ} r)
      universe-member-path {Γ} {Δ} σ r = isProp→PathP
        (λ i → rel-fibre-prop
          (zero , (λ B → action-universe-image {Γ} {Δ} σ zero B i))
          (M.tyOf {Γ} (action-univ-sub {Γ} {Δ} σ r i)))
        (action-member {Γ} {Δ}
          (zero , Image.Singleton M.ty-isSet (M.universe {Δ} zero))
          (M.univ {Δ} r) σ (native-univ-member {Δ} r))
        (native-univ-member {Γ} r)

      composition-image-path : {Γ Δ Θ : M.Con} {r : Nat}
        (R : M.Ty Θ r → hProp lzero)
        (σ : M.Sub Δ Θ) (τ : M.Sub Γ Δ) (B : M.Ty Γ r)
        → Image.Image (Image.Image R (λ A → O.reindex {Δ} {Θ} {r} A σ))
            (λ A → O.reindex {Γ} {Δ} {r} A τ) B
          ≡ Image.Image R
            (λ A → O.reindex {Γ} {Θ} {r} A (O.compose {Γ} {Δ} {Θ} σ τ)) B
      composition-image-path {Γ} {Δ} {Θ} {r} R σ τ B =
        Image.image-compose {A = M.Ty Θ r} {B = M.Ty Δ r} {C = M.Ty Γ r}
          R (λ A → O.reindex {Δ} {Θ} {r} A σ) (λ A → O.reindex {Γ} {Δ} {r} A τ) B
        ∙ Image.image-cong {A = M.Ty Θ r} {B = M.Ty Γ r} R
          (λ A → O.reindex {Γ} {Δ} {r} (O.reindex {Δ} {Θ} {r} A σ) τ)
          (λ A → O.reindex {Γ} {Θ} {r} A (O.compose {Γ} {Δ} {Θ} σ τ))
          (λ A → O.type-compose {Γ} {Δ} {Θ} {r} A σ τ) B

      composition-image-witness : {Γ Δ Θ : M.Con} {r : Nat}
        (R : M.Ty Θ r → hProp lzero)
        (σ : M.Sub Δ Θ) (τ : M.Sub Γ Δ)
        (A : M.Ty Θ r) (w : fst (R A))
        → PathP (λ i → fst (composition-image-path {Γ} {Δ} {Θ} {r}
            R σ τ (O.type-compose {Γ} {Δ} {Θ} {r} A σ τ i) i))
          ∣ O.reindex {Δ} {Θ} {r} A σ , ∣ A , w , refl ∣₁ , refl ∣₁
          ∣ A , w , refl ∣₁
      composition-image-witness {Γ} {Δ} {Θ} {r} R σ τ A w =
        isProp→PathP
          (λ i → snd (composition-image-path {Γ} {Δ} {Θ} {r}
            R σ τ (O.type-compose {Γ} {Δ} {Θ} {r} A σ τ i) i))
          ∣ O.reindex {Δ} {Θ} {r} A σ , ∣ A , w , refl ∣₁ , refl ∣₁
          ∣ A , w , refl ∣₁

      composition-image-functional : {Γ Δ Θ : M.Con} {r : Nat}
        (R : M.Ty Θ r → hProp lzero)
        (σ : M.Sub Δ Θ) (τ : M.Sub Γ Δ) (unique : Image.Functional R)
        → PathP (λ i → Image.Functional
            (λ B → composition-image-path {Γ} {Δ} {Θ} {r} R σ τ B i))
          (image-functional {B = M.Ty Γ r} {A = M.Ty Δ r} M.ty-isSet
            (Image.Image R (λ A → O.reindex {Δ} {Θ} {r} A σ))
            (λ A → O.reindex {Γ} {Δ} {r} A τ)
            (image-functional {B = M.Ty Δ r} {A = M.Ty Θ r}
              M.ty-isSet R (λ A → O.reindex {Δ} {Θ} {r} A σ) unique))
          (image-functional {B = M.Ty Γ r} {A = M.Ty Θ r}
            M.ty-isSet R
            (λ A → O.reindex {Γ} {Θ} {r} A (O.compose {Γ} {Δ} {Θ} σ τ)) unique)
      composition-image-functional {Γ} {Δ} {Θ} {r} R σ τ unique =
        isProp→PathP
          (λ i → functional-prop M.ty-isSet
            (λ B → composition-image-path {Γ} {Δ} {Θ} {r} R σ τ B i))
          (image-functional {B = M.Ty Γ r} {A = M.Ty Δ r} M.ty-isSet
            (Image.Image R (λ A → O.reindex {Δ} {Θ} {r} A σ))
            (λ A → O.reindex {Γ} {Δ} {r} A τ)
            (image-functional {B = M.Ty Δ r} {A = M.Ty Θ r}
              M.ty-isSet R (λ A → O.reindex {Δ} {Θ} {r} A σ) unique))
          (image-functional {B = M.Ty Γ r} {A = M.Ty Θ r}
            M.ty-isSet R
            (λ A → O.reindex {Γ} {Θ} {r} A (O.compose {Γ} {Δ} {Θ} σ τ)) unique)

    -- Recover a native pairing guard from an image member, using only semantic
    -- data. This also handles reconstructed variables without source recursion.
    abstract
      pair-member-guard : {Γ Δ : M.Con} {r : Nat} (D : M.Ty Δ r)
        (R : M.Ty Δ r → hProp lzero) → fst (R D) → Image.Functional R
        → (σ : M.Sub Γ Δ) (t : M.Tm Γ)
        → RankedFiber (Image.Image R (λ B → O.reindex {Γ} {Δ} B σ)) (M.tyOf {Γ} t)
        → M.tyOf {Γ} t ≡ (r , M.subTy {Γ} {Δ} D σ)
      pair-member-guard {Γ} {Δ} {r} D R w unique σ t member =
        to-image (M.tyOf {Γ} t) member
          ∙ cong (λ B → r , B) (O.reindex-native {Γ} {Δ} D σ)
        where
        target : M.Ty Γ r
        target = O.reindex {Γ} {Δ} {r} D σ
        to-image : (X : M.RankedTy Γ)
          → RankedFiber (Image.Image R (λ B → O.reindex {Γ} {Δ} B σ)) X
          → X ≡ (r , target)
        to-image (s , B) (q , e) = ranked-path q
          (image-functional M.ty-isSet R (λ C → O.reindex {Γ} {Δ} C σ)
            unique _ target e ∣ D , w , refl ∣₁)

    abstract
      application-member : (application : Application.Application model) → {Γ : M.Con} {a b : Nat}
        (D : M.Ty Γ a) (E : M.Ty (M.ext Γ D) b) (R : M.Ty (M.ext Γ D) b → hProp lzero)
        → fst (R E) → (f x : M.Tm Γ)
        → (pf : M.tyOf {Γ} f ≡ (max (suc a) b , M.Pi {Γ} D E))
        → (px : M.tyOf {Γ} x ≡ (a , M.subTy {Γ} {Γ} D (M.id {Γ})))
        → RankedFiber (Image.Image R (λ B → O.reindex {Γ} {M.ext Γ D} B
            (M.pair {Γ} {Γ} {a} {D} (M.id {Γ}) x px)))
          (M.tyOf {Γ} (Application.Application.apply application {Γ} {a} {b} D E f x pf px))
      application-member application {Γ} {a} {b} D E R w f x pf px = subst
        (RankedFiber (Image.Image R (λ B → O.reindex {Γ} {M.ext Γ D} B σ)))
        (sym (Application.Application.apply-type application {Γ} {a} {b} D E f x pf px))
        (ranked-pack (Image.Image R (λ B → O.reindex {Γ} {M.ext Γ D} B σ))
          (M.subTy {Γ} {M.ext Γ D} E σ)
          ∣ E , w , sym (O.reindex-native {Γ} {M.ext Γ D} E σ) ∣₁)
        where
        σ : M.Sub Γ (M.ext Γ D)
        σ = M.pair {Γ} {Γ} {a} {D} (M.id {Γ}) x px

    variable-pair-guard : {Γ Δ : M.Con} {r : Nat} (D : M.Ty Δ r)
      (R : M.Ty Δ r → hProp lzero) → fst (R D) → Image.Functional R
      → (σ : M.Sub Γ (M.ext Δ D))
      → M.tyOf {Γ} (C.sndS {Γ} {Δ} {A = D} σ)
        ≡ (r , M.subTy {Γ} {Δ} D (C.fstS {Γ} {Δ} {A = D} σ))
    variable-pair-guard {Γ} {Δ} {r} D R w unique σ =
      pair-member-guard {Γ} {Δ} D R w unique
        (C.fstS {Γ} {Δ} {A = D} σ) (C.sndS {Γ} {Δ} {A = D} σ)
        (transport refl (transport refl (action-variable-graph {Γ} {Δ} D R w σ)))

    -- Reproduce the source lift's actual graph guard from semantic data.
    -- Neither the lift nor any of its freshly built source terms is recursed on.
    module ProductLift {Γ Δ Ω : M.Con} {a : Nat} (A : M.Ty Δ a)
      (R : M.Ty Δ a → hProp lzero) (witness : fst (R A))
      (unique : Image.Functional R) (σ : M.Sub Γ Δ) (w : M.Sub Ω Γ)
      (fresh : M.Tm Ω)
      (member : RankedFiber
        (Image.Image (Image.Image R (λ B → O.reindex {Γ} {Δ} {a} B σ))
          (λ B → O.reindex {Ω} {Γ} {a} B w)) (M.tyOf {Ω} fresh)) where
      base : M.Sub Ω Δ
      base = O.compose {Ω} {Γ} {Δ} σ w
      guard : M.tyOf {Ω} fresh ≡ (a , M.subTy {Ω} {Δ} {a} A base)
      guard = pair-member-guard {Ω} {Δ} {a} A R witness unique base fresh
        (transport (λ i → RankedFiber
          (λ B → composition-image-path {Ω} {Γ} {Δ} {a} R σ w B i)
          (M.tyOf {Ω} fresh)) (transport refl member))
      derived : M.Sub Ω (M.ext Δ {a} A)
      derived = C.pair {Ω} {Δ} {a} {A} base fresh guard

    module ProductPath {Γ Δ : M.Con} {a b : Nat}
      (A : M.Ty Δ a) (B : M.Ty (M.ext Δ {a} A) b) (σ : M.Sub Γ Δ)
      (T : M.Ty Γ a) (e : O.reindex {Γ} {Δ} {a} A σ ≡ T)
      (base : M.Sub (M.ext Γ {a} T) Δ) (fresh : M.Tm (M.ext Γ {a} T))
      (hb : base ≡ O.compose {M.ext Γ {a} T} {Γ} {Δ} σ
        (C.fstS {M.ext Γ {a} T} {Γ} {a} {T} (M.id {M.ext Γ {a} T})))
      (ht : fresh ≡ C.sndS {M.ext Γ {a} T} {Γ} {a} {T} (M.id {M.ext Γ {a} T}))
      (p : M.tyOf {M.ext Γ {a} T} fresh ≡
        (a , M.subTy {M.ext Γ {a} T} {Δ} {a} A base)) where
      open SP.Path {A = M.Ty Δ (max (suc a) b)} {B = M.Ty Γ (max (suc a) b)}
        M.ty-isSet M.ty-isSet
        (λ D → O.reindex {Γ} {Δ} {max (suc a) b} D σ)
        (M.Pi {Δ} {a} {b} A B)
        (M.Pi {Γ} {a} {b} T
          (O.reindex {M.ext Γ {a} T} {M.ext Δ {a} A} {b} B
            (C.pair {M.ext Γ {a} T} {Δ} {a} {A} base fresh p)))
        (O.products {Γ} {Δ} {a} {b} A B σ T e base fresh hb ht p) public

    module WithApplication (application : Application.Application model) where
      mutual
        recCon : S.Con → M.Con
        recSub : ∀ {Γ Δ} → S.Sub Γ Δ → M.Sub (recCon Γ) (recCon Δ)
        recTm : ∀ {Γ} → S.Tm Γ → M.Tm (recCon Γ)
        TyGraph : ∀ {Γ r} → S.Ty Γ r → M.Ty (recCon Γ) r → hProp lzero
        Related : ∀ {Γ r} → S.Ty Γ r → M.Ty (recCon Γ) r → Set
        Related A B = fst (TyGraph A B)
        Total : ∀ {Γ r} → S.Ty Γ r → Set
        Total {Γ} {r} A = Σ (M.Ty (recCon Γ) r) (Related A)
        totalTy : ∀ {Γ r} (A : S.Ty Γ r) → Total A
        recTy : ∀ {Γ r} → S.Ty Γ r → M.Ty (recCon Γ) r
        recTy A = fst (totalTy A)
        Unique : ∀ {Γ r} → S.Ty Γ r → Set
        Unique A = Image.Functional (TyGraph A)
        uniqueTy : ∀ {Γ r} (A : S.Ty Γ r) → Unique A
        RankedGraph : ∀ {Γ} → S.RankedTy Γ → M.RankedTy (recCon Γ) → Set
        RankedGraph {Γ} (r , A) X = RankedFiber {recCon Γ} {r} (TyGraph A) X
        source-relation : ∀ {Γ} → S.RankedTy Γ → Relation (recCon Γ)
        source-relation X = fst X , TyGraph (snd X)
        classifier : ∀ {Γ} → S.Tm Γ → Relation (recCon Γ)
        classifier-coherence : ∀ {Γ} (t : S.Tm Γ)
          → classifier t ≡ source-relation (S.tyOf t)
        classifier-member : ∀ {Γ} (t : S.Tm Γ)
          → RelFiber (classifier t) (M.tyOf {recCon Γ} (recTm t))
        graph-type : ∀ {Γ} (t : S.Tm Γ)
          → RankedGraph (S.tyOf t) (M.tyOf {recCon Γ} (recTm t))
        recCon S.empty′ = M.ε
        recCon (S.ext′ Γ A) = M.ext (recCon Γ) (recTy A)
        recCon (S.setCon Γ Δ p q i j) = M.con-isSet (recCon Γ) (recCon Δ)
          (cong recCon p) (cong recCon q) i j
  
        application-value : ∀ {Γ a b} (A : S.Ty Γ a) (B : S.Ty (S.ext Γ A) b) (f x : S.Tm Γ)
          → S.tyOf f ≡ (max (suc a) b , S.Pi A B)
          → S.tyOf x ≡ (a , S.subTy A S.id) → M.Tm (recCon Γ)
        argument-guard : ∀ {Γ a} (A : S.Ty Γ a) (x : S.Tm Γ)
          → S.tyOf x ≡ (a , S.subTy A S.id)
          → M.tyOf {recCon Γ} (recTm x)
            ≡ (a , M.subTy {recCon Γ} {recCon Γ} (recTy A) (M.id {recCon Γ}))
        graph-guard : ∀ {Γ} (r : Nat) (t : S.Tm Γ)
          → S.tyOf t ≡ (zero , S.U r)
          → M.tyOf {recCon Γ} (recTm t) ≡ (zero , M.universe {recCon Γ} r)
        reindexed-guard : ∀ {Γ Δ} (r : Nat) (t : S.Tm Δ) (σ : S.Sub Γ Δ)
          → S.tyOf (S.subTm t σ) ≡ (zero , S.U r)
          → M.tyOf {recCon Γ} (O.reindexTm {recCon Γ} {recCon Δ} (recTm t) (recSub σ))
            ≡ (zero , M.universe {recCon Γ} r)
        pair-guard : ∀ {Γ Δ r} (A : S.Ty Δ r) (σ : S.Sub Γ Δ) (t : S.Tm Γ)
          → S.tyOf t ≡ (r , S.subTy A σ)
          → M.tyOf {recCon Γ} (recTm t)
            ≡ (r , M.subTy {recCon Γ} {recCon Δ} (recTy A) (recSub σ))
  
        recTm (S.app′ A B f x pf px) = application-value A B f x pf px
        recTm (S.univ′ {Γ} r) = M.univ {recCon Γ} r
        recTm (S.subTm′ {Γ} {Δ} t σ) = O.reindexTm {recCon Γ} {recCon Δ} (recTm t) (recSub σ)
        recTm (S.sndS′ {Γ} {Δ} {A = A} σ) =
          C.sndS {recCon Γ} {recCon Δ} {A = recTy A} (recSub σ)
        recTm (S.univ-sub {Γ} {Δ} r σ i) =
          action-univ-sub {recCon Γ} {recCon Δ} (recSub σ) r i
        recTm (S.tm-id {Γ} t i) = action-tm-id {recCon Γ} (recTm t) i
        recTm (S.tm-comp {Γ} {Δ} {Θ} t σ τ i) =
          action-tm-comp {recCon Γ} {recCon Δ} {recCon Θ}
            (recTm t) (recSub σ) (recSub τ) i
        recTm (S.beta-snd {Γ} {Δ} {A = A} σ t p q i) =
          native-beta-snd {recCon Γ} {recCon Δ} {A = recTy A}
            (recSub σ) (recTm t) (pair-guard A σ t p) i
        recTm (S.setTm-guarded {Γ} t u p q e i j) = M.tm-isSet
          {Γ = recCon Γ} (recTm t) (recTm u)
          (cong recTm p) (cong recTm q) i j
  
        TyGraph (S.U′ {Γ} r) B = Image.Singleton M.ty-isSet (M.universe {recCon Γ} r) B
        TyGraph (S.subTy′ {Γ} {Δ} A σ) B = Image.Image (TyGraph A)
          (λ C → O.reindex {recCon Γ} {recCon Δ} C (recSub σ)) B
        TyGraph (S.Pi′ {Γ} {a} {b} A B) T =
          Image.Singleton M.ty-isSet (M.Pi {recCon Γ} {a} {b} (recTy A) (recTy B)) T
        TyGraph (S.Pi-sub {Γ} {Δ} {a} {b} A B σ i) T = PP.image-path T i
          where
          module PL = ProductLift {recCon Γ} {recCon Δ}
            {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))} {a}
            (recTy A) (TyGraph A) (snd (totalTy A)) (uniqueTy A) (recSub σ)
            (C.fstS {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))} {recCon Γ} {a} {O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ)} (M.id {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))}))
            (C.sndS {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))} {recCon Γ} {a} {O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ)} (M.id {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))}))
            (action-variable-graph {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))} {recCon Γ} {a}
              (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))
              (Image.Image (TyGraph A) (λ D → O.reindex {recCon Γ} {recCon Δ} {a} D (recSub σ)))
              ∣ recTy A , snd (totalTy A) , refl ∣₁ (M.id {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))}))
          module PP = ProductPath {recCon Γ} {recCon Δ} {a} {b}
            (recTy A) (recTy B) (recSub σ)
            (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))
            refl PL.base
            (C.sndS {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))} {recCon Γ} {a} {O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ)} (M.id {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))})) refl refl PL.guard
        TyGraph (S.El {Γ} r t p) B = DecodeGraph {recCon Γ} r (recTm t) B
        TyGraph (S.El-sub {Γ} {Δ} r t p σ q i) B =
          action-decode-image {recCon Γ} {recCon Δ} r (recTm t) (graph-guard r t p) (recSub σ) B i
        TyGraph (S.El-univ {Γ} r i) B = decode-universe-graph {recCon Γ} r B i
        TyGraph (S.U-sub {Γ} {Δ} r σ i) B =
          action-universe-image {recCon Γ} {recCon Δ} (recSub σ) r B i
        TyGraph (S.ty-id {Γ} A i) B = action-identity-image {recCon Γ} (TyGraph A) B i
        TyGraph (S.ty-comp {Γ} {Δ} {Θ} {r} A σ τ i) B =
          composition-image-path {recCon Γ} {recCon Δ} {recCon Θ} {r}
            (TyGraph A) (recSub σ) (recSub τ) B i
        TyGraph (S.setTy A B p q i j) C = isSetHProp (TyGraph A C) (TyGraph B C)
          (λ k → TyGraph (p k) C) (λ k → TyGraph (q k) C) i j
  
        recSub (S.id′ {Γ}) = M.id {recCon Γ}
        recSub (S.comp {Γ} {Δ} {Θ} σ τ) = O.compose {recCon Γ} {recCon Δ} {recCon Θ}
          (recSub σ) (recSub τ)
        recSub (S.eps {Γ}) = C.eps {recCon Γ}
        -- BEGINCONTEXTUALPAIRINTERPRETATION
        recSub (S.pair {Γ} {Δ} {A = A} σ t p) =
          C.pair {recCon Γ} {recCon Δ} {A = recTy A} (recSub σ) (recTm t)
            (pair-guard A σ t p)
        -- ENDCONTEXTUALPAIRINTERPRETATION
        recSub (S.fstS′ {Γ} {Δ} {A = A} σ) =
          C.fstS {recCon Γ} {recCon Δ} {A = recTy A} (recSub σ)
        recSub (S.id-left {Γ} {Δ} σ i) =
          O.left {recCon Γ} {recCon Δ} (recSub σ) i
        recSub (S.id-right {Γ} {Δ} σ i) =
          O.right {recCon Γ} {recCon Δ} (recSub σ) i
        recSub (S.assoc {Γ} {Δ} {Θ} {Ξ} σ τ ν i) =
          O.assoc {recCon Γ} {recCon Δ} {recCon Θ} {recCon Ξ}
            (recSub σ) (recSub τ) (recSub ν) i
        recSub (S.eta-empty {Γ} σ i) = C.eps-unique {recCon Γ} (recSub σ) i
        recSub (S.beta-fst {Γ} {Δ} {A = A} σ t p i) =
          native-beta-fst {recCon Γ} {recCon Δ} {A = recTy A}
            (recSub σ) (recTm t) (pair-guard A σ t p) i
        recSub (S.eta-pair {Γ} {Δ} {A = A} σ i) =
          native-eta-pair {recCon Γ} {recCon Δ} {A = recTy A} (recSub σ)
            (variable-pair-guard {recCon Γ} {recCon Δ} (recTy A) (TyGraph A)
              (snd (totalTy A)) (uniqueTy A) (recSub σ)) i
        recSub (S.pair-comp {Γ} {Δ} {Θ} {r} {A} σ t p τ q i) =
          O.pair-compose {recCon Γ} {recCon Δ} {recCon Θ} {r} {recTy A}
            (recSub σ) (recTm t) (pair-guard A σ t p) (recSub τ)
            (pair-member-guard {recCon Γ} {recCon Θ} (recTy A) (TyGraph A)
              (snd (totalTy A)) (uniqueTy A)
              (O.compose {recCon Γ} {recCon Δ} {recCon Θ} (recSub σ) (recSub τ))
              (O.reindexTm {recCon Γ} {recCon Δ} (recTm t) (recSub τ))
              (transport (λ j → RankedGraph (q j)
                (M.tyOf {recCon Γ} (O.reindexTm {recCon Γ} {recCon Δ} (recTm t) (recSub τ))))
                (transport (λ j → RelFiber
                  (action-relation {recCon Γ} {recCon Δ} (classifier-coherence t j) (recSub τ))
                  (M.tyOf {recCon Γ} (O.reindexTm {recCon Γ} {recCon Δ} (recTm t) (recSub τ))))
                  (action-member {recCon Γ} {recCon Δ} (classifier t) (recTm t)
                    (recSub τ) (classifier-member t))))) i
        recSub (S.setSub {Γ} {Δ} σ τ p q i j) = M.sub-isSet
          {Γ = recCon Γ} {Δ = recCon Δ}
          (recSub σ) (recSub τ) (cong recSub p) (cong recSub q) i j
  
        related-prop : ∀ {Γ r} (A : S.Ty Γ r) (B : M.Ty (recCon Γ) r)
          → isProp (Related A B)
        related-prop A B = snd (TyGraph A B)
        totalTy (S.U′ {Γ} r) = M.universe {recCon Γ} r , refl
        totalTy (S.subTy′ {Γ} {Δ} A σ) = Image.image-total (TyGraph A)
          (λ C → O.reindex {recCon Γ} {recCon Δ} C (recSub σ)) (totalTy A)
        totalTy (S.Pi′ {Γ} {a} {b} A B) = M.Pi {recCon Γ} {a} {b} (recTy A) (recTy B) , refl
        totalTy (S.Pi-sub {Γ} {Δ} {a} {b} A B σ i) = PP.total-path i
          where
          module PL = ProductLift {recCon Γ} {recCon Δ}
            {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))} {a}
            (recTy A) (TyGraph A) (snd (totalTy A)) (uniqueTy A) (recSub σ)
            (C.fstS {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))} {recCon Γ} {a} {O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ)} (M.id {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))}))
            (C.sndS {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))} {recCon Γ} {a} {O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ)} (M.id {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))}))
            (action-variable-graph {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))} {recCon Γ} {a}
              (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))
              (Image.Image (TyGraph A) (λ D → O.reindex {recCon Γ} {recCon Δ} {a} D (recSub σ)))
              ∣ recTy A , snd (totalTy A) , refl ∣₁ (M.id {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))}))
          module PP = ProductPath {recCon Γ} {recCon Δ} {a} {b}
            (recTy A) (recTy B) (recSub σ)
            (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))
            refl PL.base
            (C.sndS {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))} {recCon Γ} {a} {O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ)} (M.id {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))})) refl refl PL.guard
        totalTy (S.El {Γ} r t p) = M.El {recCon Γ} r (recTm t) q , decode-member {recCon Γ} r (recTm t) q
          where q = graph-guard r t p
        totalTy (S.U-sub {Γ} {Δ} r σ i) = value i ,
          isProp→PathP (λ j → snd
            (action-universe-image {recCon Γ} {recCon Δ} (recSub σ) r (value j) j))
            (∣ M.universe {recCon Δ} r , refl , refl ∣₁) refl i
          where value = action-universe {recCon Γ} {recCon Δ} (recSub σ) r
        totalTy (S.ty-id {Γ} A i) = value i ,
          isProp→PathP
            (λ j → snd (action-identity-image {recCon Γ} (TyGraph A) (value j) j))
            ∣ recTy A , snd (totalTy A) , refl ∣₁ (snd (totalTy A)) i
          where value = action-id {recCon Γ} (recTy A)
        totalTy (S.ty-comp {Γ} {Δ} {Θ} {r} A σ τ i) = value i ,
          composition-image-witness {recCon Γ} {recCon Δ} {recCon Θ} {r}
            (TyGraph A) (recSub σ) (recSub τ) (recTy A) (snd (totalTy A)) i
          where
          value = O.type-compose {recCon Γ} {recCon Δ} {recCon Θ} {r}
            (recTy A) (recSub σ) (recSub τ)
        totalTy (S.El-sub {Γ} {Δ} r t p σ q i) =
          action-decode-total {recCon Γ} {recCon Δ} r (recTm t) (graph-guard r t p)
            (recSub σ) (reindexed-guard r t σ q) i
        totalTy (S.El-univ {Γ} r i) = decode-universe-total {recCon Γ} r (native-univ-guard {recCon Γ} r) i
        totalTy (S.setTy A B p q i j) = isSet→SquareP
          (λ i j → isSetΣ M.ty-isSet (λ C → isProp→isSet
            (snd (isSetHProp (TyGraph A C) (TyGraph B C)
              (λ k → TyGraph (p k) C) (λ k → TyGraph (q k) C) i j))))
          (λ k → totalTy (p k)) (λ k → totalTy (q k))
          (λ _ → totalTy A) (λ _ → totalTy B) i j
  
        application-value {Γ} {a} {b} A B f x pf px =
          Application.Application.apply application {recCon Γ} {a} {b}
            (recTy A) (recTy B) (recTm f) (recTm x)
            (singleton-member-guard {recCon Γ}
              (M.Pi {recCon Γ} {a} {b} (recTy A) (recTy B)) (M.tyOf {recCon Γ} (recTm f))
              (transport (λ i → RankedGraph (pf i) (M.tyOf {recCon Γ} (recTm f))) (graph-type f))) (argument-guard A x px)

        uniqueTy (S.U′ r) B C p q = p ∙ sym q
        uniqueTy (S.subTy′ {Γ} {Δ} A σ) = image-functional M.ty-isSet (TyGraph A)
          (λ C → O.reindex {recCon Γ} {recCon Δ} C (recSub σ)) (uniqueTy A)
        uniqueTy (S.Pi′ A B) T U p q = p ∙ sym q
        uniqueTy (S.Pi-sub {Γ} {Δ} {a} {b} A B σ i) = PP.functional-path
          (image-functional M.ty-isSet
            (Image.Singleton M.ty-isSet (M.Pi {recCon Δ} {a} {b} (recTy A) (recTy B)))
            (λ D → O.reindex {recCon Γ} {recCon Δ} {max (suc a) b} D (recSub σ))
            (λ C D p q → p ∙ sym q)) i
          where
          module PL = ProductLift {recCon Γ} {recCon Δ}
            {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))} {a}
            (recTy A) (TyGraph A) (snd (totalTy A)) (uniqueTy A) (recSub σ)
            (C.fstS {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))} {recCon Γ} {a} {O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ)} (M.id {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))}))
            (C.sndS {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))} {recCon Γ} {a} {O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ)} (M.id {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))}))
            (action-variable-graph {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))} {recCon Γ} {a}
              (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))
              (Image.Image (TyGraph A) (λ D → O.reindex {recCon Γ} {recCon Δ} {a} D (recSub σ)))
              ∣ recTy A , snd (totalTy A) , refl ∣₁ (M.id {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))}))
          module PP = ProductPath {recCon Γ} {recCon Δ} {a} {b}
            (recTy A) (recTy B) (recSub σ)
            (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))
            refl PL.base
            (C.sndS {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))} {recCon Γ} {a} {O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ)} (M.id {M.ext (recCon Γ) {a} (O.reindex {recCon Γ} {recCon Δ} {a} (recTy A) (recSub σ))})) refl refl PL.guard
        uniqueTy (S.El {Γ} r t p) = decode-functional {recCon Γ} r (recTm t)
        uniqueTy (S.El-sub {Γ} {Δ} r t p σ q i) =
          action-decode-functional {recCon Γ} {recCon Δ} r (recTm t) (graph-guard r t p) (recSub σ) i
        uniqueTy (S.El-univ {Γ} r i) = decode-universe-functional {recCon Γ} r i
        uniqueTy (S.U-sub {Γ} {Δ} r σ i) = isProp→PathP
          (λ j → functional-prop M.ty-isSet
            (λ B → action-universe-image {recCon Γ} {recCon Δ} (recSub σ) r B j))
          (image-functional M.ty-isSet
            (Image.Singleton M.ty-isSet (M.universe {recCon Δ} r))
            (λ C → O.reindex {recCon Γ} {recCon Δ} C (recSub σ))
            (λ B C p q → p ∙ sym q))
          (λ B C p q → p ∙ sym q) i
        uniqueTy (S.ty-id {Γ} A i) = isProp→PathP
          (λ j → functional-prop M.ty-isSet
            (λ B → action-identity-image {recCon Γ} (TyGraph A) B j))
          (image-functional M.ty-isSet (TyGraph A)
            (λ B → O.reindex {recCon Γ} {recCon Γ} B (M.id {recCon Γ})) (uniqueTy A))
          (uniqueTy A) i
        uniqueTy (S.ty-comp {Γ} {Δ} {Θ} {r} A σ τ i) =
          composition-image-functional {recCon Γ} {recCon Δ} {recCon Θ} {r}
            (TyGraph A) (recSub σ) (recSub τ) (uniqueTy A) i
        uniqueTy (S.setTy A B p q i j) = isSet→SquareP
          (λ i j → isProp→isSet (functional-prop M.ty-isSet
            (λ C → isSetHProp (TyGraph A C) (TyGraph B C)
              (λ k → TyGraph (p k) C) (λ k → TyGraph (q k) C) i j)))
          (λ k → uniqueTy (p k)) (λ k → uniqueTy (q k))
          (λ _ → uniqueTy A) (λ _ → uniqueTy B) i j
  
        pair-guard {Γ} {Δ} {r} A σ t p =
          pair-member-guard {recCon Γ} {recCon Δ} (recTy A) (TyGraph A)
            (snd (totalTy A)) (uniqueTy A) (recSub σ) (recTm t)
            (transport (λ i → RankedGraph (p i) (M.tyOf {recCon Γ} (recTm t))) (graph-type t))

        argument-guard {Γ} {a} A x px =
          pair-member-guard {recCon Γ} {recCon Γ} {a} (recTy A) (TyGraph A)
            (snd (totalTy A)) (uniqueTy A) (M.id {recCon Γ}) (recTm x)
            (transport (λ i → RankedGraph (px i) (M.tyOf {recCon Γ} (recTm x))) (graph-type x))

        classifier (S.app′ {Γ} {a} {b} A B f x pf px) = b , Image.Image
          {A = M.Ty (M.ext (recCon Γ) {a} (recTy A)) b} {B = M.Ty (recCon Γ) b}
          (TyGraph B)
          (λ D → O.reindex {recCon Γ} {M.ext (recCon Γ) (recTy A)} D
            (M.pair {recCon Γ} {recCon Γ} {a} {recTy A} (M.id {recCon Γ}) (recTm x)
              (argument-guard A x px)))
        classifier (S.univ′ {Γ} r) =
          zero , Image.Singleton M.ty-isSet (M.universe {recCon Γ} zero)
        classifier (S.subTm′ {Γ} {Δ} t σ) =
          action-relation {recCon Γ} {recCon Δ} (classifier t) (recSub σ)
        classifier (S.sndS′ {Γ} {Δ} {r} {A} σ) = r , Image.Image (TyGraph A)
          (λ B → O.reindex {recCon Γ} {recCon Δ} B
            (C.fstS {recCon Γ} {recCon Δ} {A = recTy A} (recSub σ)))
        classifier (S.tm-id {Γ} t i) = fst (classifier t) ,
          (λ B → action-identity-image {recCon Γ} (snd (classifier t)) B i)
        classifier (S.univ-sub {Γ} {Δ} r σ i) = zero ,
          (λ B → action-universe-image {recCon Γ} {recCon Δ} (recSub σ) zero B i)
        classifier (S.tm-comp {Γ} {Δ} {Θ} t σ τ i) = fst (classifier t) ,
          (λ B → composition-image-path {recCon Γ} {recCon Δ} {recCon Θ}
            (snd (classifier t)) (recSub σ) (recSub τ) B i)
        classifier (S.beta-snd {Γ} {Δ} {r} {A} σ t p q i) =
          follow (λ j → source-relation (q j)) (classifier-coherence t) i
        classifier (S.setTm-guarded {Γ} t u p q e i j) = relation-set
          (classifier t) (classifier u) (cong classifier p) (cong classifier q) i j
  
        classifier-coherence (S.app′ A B f x pf px) = refl
        classifier-coherence (S.univ′ r) = refl
        classifier-coherence (S.subTm′ {Γ} {Δ} t σ) =
          cong (λ R → action-relation {recCon Γ} {recCon Δ} R (recSub σ))
            (classifier-coherence t)
        classifier-coherence (S.sndS′ σ) = refl
        classifier-coherence (S.univ-sub r σ i) = refl
        classifier-coherence (S.tm-id {Γ} t i) j = fst (classifier-coherence t j) ,
          (λ B → action-identity-image {recCon Γ}
            (snd (classifier-coherence t j)) B i)
        classifier-coherence (S.tm-comp {Γ} {Δ} {Θ} t σ τ i) j =
          fst (classifier-coherence t j) ,
          (λ B → composition-image-path {recCon Γ} {recCon Δ} {recCon Θ}
            (snd (classifier-coherence t j)) (recSub σ) (recSub τ) B i)
        classifier-coherence (S.beta-snd {Γ} {Δ} {r} {A} σ t p q i) =
          follow-coherence (λ j → source-relation (q j)) (classifier-coherence t) i
        classifier-coherence (S.setTm-guarded {Γ} t u p q e i j) =
          isSet→SquareP
            (λ i j → isProp→isSet (relation-set
              (relation-set (classifier t) (classifier u)
                (cong classifier p) (cong classifier q) i j)
              (source-relation (e i j))))
            (λ k → classifier-coherence (p k)) (λ k → classifier-coherence (q k))
            (λ _ → classifier-coherence t) (λ _ → classifier-coherence u) i j
  
        classifier-member (S.app′ {Γ} {a} {b} A B f x pf px) =
          application-member application {recCon Γ} {a} {b} (recTy A) (recTy B) (TyGraph B)
            (snd (totalTy B)) (recTm f) (recTm x) (singleton-member-guard {recCon Γ}
              (M.Pi {recCon Γ} {a} {b} (recTy A) (recTy B)) (M.tyOf {recCon Γ} (recTm f))
              (transport (λ i → RankedGraph (pf i) (M.tyOf {recCon Γ} (recTm f))) (graph-type f)))
            (argument-guard A x px)
        classifier-member (S.univ′ {Γ} r) = native-univ-member {recCon Γ} r
        classifier-member (S.subTm′ {Γ} {Δ} t σ) =
          action-member {recCon Γ} {recCon Δ} (classifier t) (recTm t) (recSub σ)
            (classifier-member t)
        classifier-member (S.sndS′ {Γ} {Δ} {r} {A} σ) =
          action-variable-graph {recCon Γ} {recCon Δ} {r} (recTy A) (TyGraph A)
            (snd (totalTy A)) (recSub σ)
        classifier-member (S.univ-sub {Γ} {Δ} r σ i) =
          universe-member-path {recCon Γ} {recCon Δ} (recSub σ) r i
        classifier-member (S.tm-id {Γ} t i) = isProp→PathP
          (λ j → rel-fibre-prop
            (fst (classifier t) , (λ B → action-identity-image {recCon Γ}
              (snd (classifier t)) B j))
            (M.tyOf {recCon Γ} (action-tm-id {recCon Γ} (recTm t) j)))
          (action-member {recCon Γ} {recCon Γ} (classifier t) (recTm t)
            (M.id {recCon Γ}) (classifier-member t)) (classifier-member t) i
        classifier-member (S.tm-comp {Γ} {Δ} {Θ} t σ τ i) = isProp→PathP
          (λ j → rel-fibre-prop
            (fst (classifier t) , (λ B → composition-image-path
              {recCon Γ} {recCon Δ} {recCon Θ}
              (snd (classifier t)) (recSub σ) (recSub τ) B j))
            (M.tyOf {recCon Γ} (action-tm-comp {recCon Γ} {recCon Δ} {recCon Θ}
              (recTm t) (recSub σ) (recSub τ) j)))
          (action-member {recCon Γ} {recCon Δ}
            (action-relation {recCon Δ} {recCon Θ} (classifier t) (recSub σ))
            (O.reindexTm {recCon Δ} {recCon Θ} (recTm t) (recSub σ)) (recSub τ)
            (action-member {recCon Δ} {recCon Θ} (classifier t) (recTm t)
              (recSub σ) (classifier-member t)))
          (action-member {recCon Γ} {recCon Θ} (classifier t) (recTm t)
            (O.compose {recCon Γ} {recCon Δ} {recCon Θ} (recSub σ) (recSub τ))
            (classifier-member t)) i
        classifier-member (S.beta-snd {Γ} {Δ} {r} {A} σ t p q i) = isProp→PathP
          (λ j → rel-fibre-prop
            (follow (λ k → source-relation (q k)) (classifier-coherence t) j)
            (M.tyOf {recCon Γ}
            (native-beta-snd {recCon Γ} {recCon Δ} {A = recTy A}
              (recSub σ) (recTm t) (pair-guard A σ t p) j)))
          (action-variable-graph {recCon Γ} {recCon Δ} {r} (recTy A) (TyGraph A) (snd (totalTy A))
            (C.pair {recCon Γ} {recCon Δ} {A = recTy A}
              (recSub σ) (recTm t) (pair-guard A σ t p)))
          (classifier-member t) i
        classifier-member (S.setTm-guarded {Γ} t u p q e i j) = isSet→SquareP
          (λ i j → isProp→isSet (rel-fibre-prop
            (relation-set (classifier t) (classifier u)
              (cong classifier p) (cong classifier q) i j)
            (M.tyOf {recCon Γ} (M.tm-isSet {Γ = recCon Γ}
              (recTm t) (recTm u) (cong recTm p) (cong recTm q) i j))))
          (λ k → classifier-member (p k)) (λ k → classifier-member (q k))
          (λ _ → classifier-member t) (λ _ → classifier-member u) i j
  
        graph-type {Γ} t = transport
          (λ i → RelFiber (classifier-coherence t i) (M.tyOf {recCon Γ} (recTm t)))
          (classifier-member t)
  
        graph-guard {Γ} r t p = universe-member-guard {recCon Γ} r
          (M.tyOf {recCon Γ} (recTm t))
          (transport (λ i → RankedGraph (p i) (M.tyOf {recCon Γ} (recTm t))) (graph-type t))
  
        reindexed-guard {Γ} {Δ} r t σ q = universe-member-guard {recCon Γ} r
          (M.tyOf {recCon Γ} (O.reindexTm {recCon Γ} {recCon Δ} (recTm t) (recSub σ)))
          (transport (λ i → RankedGraph (q i)
            (M.tyOf {recCon Γ} (O.reindexTm {recCon Γ} {recCon Δ} (recTm t) (recSub σ))))
            (transport (λ i → RelFiber
              (action-relation {recCon Γ} {recCon Δ} (classifier-coherence t i) (recSub σ))
              (M.tyOf {recCon Γ} (O.reindexTm {recCon Γ} {recCon Δ} (recTm t) (recSub σ))))
              (action-member {recCon Γ} {recCon Δ} (classifier t) (recTm t)
                (recSub σ) (classifier-member t))))
  

      total-contractible : ∀ {Γ r} (A : S.Ty Γ r) → isContr (Total A)
      total-contractible A = totalTy A , λ u → Σ≡Prop (related-prop A)
        (uniqueTy A (recTy A) (fst u) (snd (totalTy A)) (snd u))
  
      recRanked : ∀ {Γ} → S.RankedTy Γ → M.RankedTy (recCon Γ)
      recRanked (r , A) = r , recTy A
  
      -- BEGINCONTEXTUALTYPEPRESERVATION
      type-preservation : ∀ {Γ} (t : S.Tm Γ)
        → M.tyOf {recCon Γ} (recTm t) ≡ recRanked (S.tyOf t)
      type-preservation {Γ} t =
        conclude (S.tyOf t) (M.tyOf {recCon Γ} (recTm t)) (graph-type t)
        where
        conclude : (X : S.RankedTy Γ) (Y : M.RankedTy (recCon Γ))
          → RankedGraph X Y → Y ≡ recRanked X
        conclude (r , A) (s , B) (p , q) = ranked-path {Γ = recCon Γ}
          {r = s} {s = r} {A = B} {B = recTy A} p
          (uniqueTy A _ (recTy A) q (snd (totalTy A)))
      -- ENDCONTEXTUALTYPEPRESERVATION
  
      substitution-preservation : ∀ {Γ Δ r} (A : S.Ty Δ r) (σ : S.Sub Γ Δ)
        → recTy (S.subTy A σ) ≡ O.reindex {recCon Γ} {recCon Δ} (recTy A) (recSub σ)
      substitution-preservation A σ = refl

  module Standard (application : Application.Application model) = Graph.WithApplication standard application

module Interpret (model : Interface.Model) (application : Application.Application model) where
  open ModelInterpret model public
  module Applied = ModelInterpret.Standard model application
  open Applied public
