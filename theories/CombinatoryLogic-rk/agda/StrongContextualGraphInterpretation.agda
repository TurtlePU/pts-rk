{-# OPTIONS --cubical --safe --guardedness #-}
module StrongContextualGraphInterpretation where

-- Context-relative graph interpretation against StrongCombinatory.
-- Target operations are supplied by independent native instances.
open import PTSPrelude
open import Cubical.Data.Unit using (Unit; tt)
open import Agda.Primitive using (lzero; Level)
open import Cubical.Foundations.Prelude using (J; isProp; isProp→isSet; isProp→PathP; substRefl; toPathP; ~_)
open import Cubical.Foundations.HLevels using (hProp; isPropΣ; isSetHProp; isSet→SquareP)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT
import DisplayedImages as Image
import NominalModel as Interface
import NominalIrrelevantPair as Pair
import NominalOperations as N
import NominalContextComprehension as Comprehension
import NominalContextEta as Eta
import NominalContextProduct as Product
import NominalRelationalProduct as RelProduct
import FunctionalRelationPath as RelationPath
import NominalContextDecoderGraph as DecoderGraph
import NominalContextEquality as Equality
import NominalModelCodes as CodeLaws
import NominalContextAtomRecipes as AtomRecipes
import NominalRelationalAtoms as RelAtoms
import NominalContextKPRecipes as KPRecipes
import NominalContextKDirect as KDirect
import NominalKPTypes as KPTypes
import NominalKPValues as KPValues
import NativeCombinators as Raw
import NormalizedModelAtoms as OriginalAtoms
import NominalSConstructor as SConstructor
import NominalContextSDirect as SDirect
import FunctionalDependentGraph as Functional
import FunctionalDependentImage as DepImage
import NominalFiniteProductGraphs as FiniteGraphs
import FunctionalSingletonPath as SingletonPath
import NominalTelescopeInstantiation as Instantiation
import NominalTelescopeEvaluation as Evaluation
import FunctionalGraphTotality as GraphTotality
import NominalReflexiveProjections as Projections
import CombinatoryCatalogueGraphSplit as CatalogueGraph
import NominalDirectStages as DirectStages
import NominalStageTelescope as StageTel
import NominalTelescopeReadout as TelReadout
import NominalStructure as Structure
import NominalFiniteSubstitution as FiniteSubstitution
import NativeCatalogueAtoms as RawAtoms
import NativeTyping as NativeTyping
import NativeInversion as NativeInversion
import NormalizedSubstitution as NativeSubstitution
import NormalizedNaturalModel as NativeContext
import BoundedReduction as R
import FiniteSyntax as FS
open import NominalStructure using (body; code)
import NominalFiniteBeta as FiniteBeta
import NominalFiniteDecoding as FiniteDecoding
import NominalContextOpened as OpenedBase
import NominalTupleApplication as Tuples
import NominalAdaptedChains as AdaptedChains
import NominalCatalogueAtoms as CatalogueAtoms
import NominalCatalogueTypes as CatalogueTypes
import NominalClassifierAtoms as ClassifierAtoms
import CatalogueBasis as Basis
import NominalTotalDecoder as Decoder
import NominalTotalApplication as Application
import NominalApplicationNaturality as AppNatural
import NominalReindexingCodes as Reindexing
import NominalContextualApplication as Existing
import StrongCombinatory as S
import CombinatoryAnnotatedCode as Ann
import CombinatoryRawBracket as BracketRaw
import CombinatoryLiteralPatterns as Pattern
import CombinatoryCanonicalCatalogue as Canonical
import DependentBracketImages as Runtime
import NominalRepresentation as Representation
import NominalLiteralEquality as LiteralEquality
import CombinatoryLiteralEquality as SourceEquality
import CatalogueStages as St
import NativeCatalogueTelescope as StageRaw
import NormalizedStageAtoms as StageAtoms
private module Syntax = Ann.Syntax Ann.CatalogueAtom

record PathValue {ℓ : Level} {A : Set ℓ} (x y : A) : Set ℓ where
  constructor path-value
  field
    path : x ≡ y
  at : I → A
  at i = path i

record Target : Set₁ where
  constructor inputs
  field
    baseModel : Interface.Model
    decoder : Decoder.TotalDecoder (Pair.Adapt.toModel baseModel)
    application : Application.TotalApplication (Pair.Adapt.toModel baseModel)
    action : Reindexing.Reindexing (Pair.Adapt.toModel baseModel)
    projection-images : Instantiation.ProjectionImages (Pair.Adapt.toModel baseModel)
    atoms : CatalogueAtoms.Atoms (Pair.Adapt.toModel baseModel)
    classifiers : ClassifierAtoms.Atoms (Pair.Adapt.toModel baseModel)
    constants : KPValues.Values (Pair.Adapt.toModel baseModel)
    codes : CodeLaws.CodeLaws (Pair.Adapt.toModel baseModel)
    soriginal : {γ : N.Con} (a b c : Nat) → SConstructor.Build.Original (Pair.Adapt.toModel baseModel) decoder application codes γ a b c
    stageOriginal : {γ : N.Con} (s : St.Scheme) → Σ (N.Tm γ)
      (λ t → Interface.Model.tyOf (Pair.Adapt.toModel baseModel) t
        ≡ (St.type-rank s , N.ty (StageAtoms.stageType (N.rawCon γ) s)))
    stage-code : {γ : N.Con} (s : St.Scheme) → body (fst (stageOriginal {γ} s)) ≡ StageRaw.subject s
    s-code : {γ : N.Con} (a b c : Nat) → body (fst (soriginal {γ} a b c)) ≡ Raw.S a b c

module Interpret (parameters : Target) where
  open Target parameters
  model : Interface.Model
  model = Pair.Adapt.toModel baseModel
  module M = Interface.Model model
  module Const = KPValues.Values constants
  module KP = KPTypes.Types model
  private module KPCode = KPTypes.Comparison model codes
  private module TypesCode = CatalogueTypes.Comparison model codes
  module KPR = KPRecipes.Recipes model decoder
  module KD = KDirect.Recipes model decoder
  module At = CatalogueAtoms.Atoms atoms
  module Class = ClassifierAtoms.Atoms classifiers
  module Types = CatalogueTypes.Types model
  module Recipes = AtomRecipes.Recipes model decoder
  module Rel = RelAtoms.Table model decoder
  module Change = CatalogueAtoms.Change model
  module SD = SDirect.Recipes model decoder application
  private module Eval = Evaluation.Adapted model decoder application codes projection-images action
  private module TargetTel = StageTel.Telescope Eval.target
  private module TargetReadout = TelReadout.Telescope Eval.target
  private module TargetTuple = Instantiation.Telescope Eval.target Eval.projections Eval.reindexing
  module D = Decoder.TotalDecoder decoder
  module Codes = CodeLaws.CodeLaws codes
  module Decoded = Decoder.Adapt model decoder
  module Ap = Application.TotalApplication application
  module Base = Existing.ModelInterpret model
  module H = Base.Graph Base.standard
  open Base using (RankedFiber; singleton-member-guard; native-univ-member)
  guarded = Application.asApplication application
  module Chain = Tuples.Chains model guarded
  module Finite = FiniteBeta.Laws model guarded
  module FiniteS = FiniteSubstitution.Laws model guarded
  module FiniteD = FiniteDecoding.Laws model decoder guarded codes
  module Opened = OpenedBase.Laws model decoder guarded codes
  module RepOps = Representation.Operations model codes action application
  module Natural = AppNatural.Laws model guarded M.subTm (Reindexing.Reindexing.term-sound action)

  point : (γ : M.Con) → Ann.CatalogueAtom → M.Tm γ
  point γ (Ann.base (Ann.K a b)) = Const.K {γ} a b
  point γ (Ann.base (Ann.P a b)) = Const.P {γ} a b
  point γ (Ann.base (Ann.S a b c)) = fst (soriginal {γ} a b c)
  point γ (Ann.classifier h) = Class.classifier {γ} h
  point γ (Ann.stage s) = fst (stageOriginal {γ} s)
  point γ (Ann.I1 a) = At.I1 {γ} a
  point γ (Ann.I6 a b) = At.I6 {γ} a b
  point γ (Ann.I7 a b) = At.I7 {γ} a b
  point γ (Ann.P3 a b c) = At.P3 {γ} a b c

  abstract
    point-code : (γ : M.Con) (h : Ann.CatalogueAtom)
      → body (point γ h) ≡ Runtime.expand (BracketRaw.atom-code h)
    point-code γ (Ann.base (Ann.K a b)) = Const.K-code {γ} a b
    point-code γ (Ann.base (Ann.P a b)) = Const.P-code {γ} a b
    point-code γ (Ann.base (Ann.S a b c)) = s-code {γ} a b c
    point-code γ (Ann.classifier h) = Class.classifier-code {γ} h
    point-code γ (Ann.stage s) = stage-code {γ} s
    point-code γ (Ann.I1 a) = At.I1-code {γ} a
    point-code γ (Ann.I6 a b) = At.I6-code {γ} a b
    point-code γ (Ann.I7 a b) = At.I7-code {γ} a b
    point-code γ (Ann.P3 a b c) = At.P3-code {γ} a b c

  package-set : (R : M.Con → hProp lzero) (γ : M.Con)
    → isSet (Σ (Σ M.Con (λ δ → fst (R δ))) (λ δ → M.Sub γ (fst δ)))
  package-set R γ = isSetΣ (isSetΣ M.con-isSet (λ δ → isProp→isSet (snd (R δ))))
    (λ δ → M.sub-isSet {γ} {fst δ})

  abstract
    connect : {γ : M.Con} (L U : Base.Relation γ) (R : I → Base.Relation γ)
      → L ≡ R i0 → U ≡ R i1 → L ≡ U
    connect L U R p q = p ∙ (λ i → R i) ∙ sym q
    connect-square : {γ : M.Con} (L U : Base.Relation γ) (R : I → Base.Relation γ)
      (p : L ≡ R i0) (q : U ≡ R i1)
      → PathP (λ i → connect L U R p q i ≡ R i) p q
    connect-square L U R p q = isSet→SquareP (λ _ _ → Base.relation-set)
      p q (connect L U R p q) (λ i → R i)

  abstract
    type-via : {γ : M.Con} {r : Nat} (t : M.Tm γ)
      (X Y T : M.Ty γ r) → M.tyOf {γ} t ≡ (r , X)
      → Y ≡ X → T ≡ Y → M.tyOf {γ} t ≡ (r , T)
    type-via {γ} {r} t X Y T q e p = q
      ∙ cong {A = M.Ty γ r} {B = λ _ → M.RankedTy γ}
          (λ V → r , V) (sym e ∙ sym p)

    typed-graph-member : {γ : M.Con} {r : Nat} (t : M.Tm γ)
      (R : M.Ty γ r → hProp lzero) (T : M.Ty γ r)
      → fst (R T) → M.tyOf {γ} t ≡ (r , T)
      → RankedFiber {γ} {r} R (M.tyOf {γ} t)
    typed-graph-member {γ} {r} t R T p q = subst
      (RankedFiber {γ} {r} R) (sym q) (Base.ranked-pack {γ} {r} R T p)

    typed-member : {γ : M.Con} {r : Nat} (t : M.Tm γ) (A : M.Ty γ r)
      → M.tyOf {γ} t ≡ (r , A)
      → RankedFiber {γ} {r} (Image.Singleton M.ty-isSet A) (M.tyOf {γ} t)
    typed-member {γ} {r} t A p = subst
      (RankedFiber {γ} {r} (Image.Singleton M.ty-isSet A)) (sym p)
      (Base.ranked-pack {γ} {r} (Image.Singleton M.ty-isSet A) A refl)

  abstract
    reindex-pair : {γ : M.Con} {r : Nat} (R : Base.Relation M.ε) (A : M.Ty M.ε r)
      (value : Σ (M.Tm M.ε) (λ t → M.tyOf {M.ε} t ≡ (r , A)))
      → (r , Image.Singleton M.ty-isSet A) ≡ R
      → Base.RelFiber (H.action-relation {γ} {M.ε} R (M.eps {γ}))
          (M.tyOf {γ} (M.subTm {γ} {M.ε} (fst value) (M.eps {γ})))
    reindex-pair {γ} {r} R A value e = H.action-member {γ} {M.ε} R (fst value) (M.eps {γ})
      (transport (λ i → Base.RelFiber (e i) (M.tyOf {M.ε} (fst value)))
        (typed-member {M.ε} {r} (fst value) A (snd value)))

  abstract
    reindex-graph-pair : {γ : M.Con} {r : Nat} (R : M.Ty M.ε r → hProp lzero) (T : M.Ty M.ε r)
      (value : Σ (M.Tm M.ε) (λ t → M.tyOf {M.ε} t ≡ (r , T))) → fst (R T)
      → Base.RelFiber (H.action-relation {γ} {M.ε} (r , R) (M.eps {γ}))
          (M.tyOf {γ} (M.subTm {γ} {M.ε} (fst value) (M.eps {γ})))
    reindex-graph-pair {γ} {r} R T value p = H.action-member {γ} {M.ε} (r , R) (fst value) (M.eps {γ})
      (typed-graph-member {M.ε} {r} (fst value) R T p (snd value))

  i1-head : (γ : M.Con) (a : Nat) → M.Tm γ
  i1-head γ a = M.subTm {γ} {M.ε} (At.I1 {M.ε} a) (M.eps {γ})

  abstract
    i1-head-member : (γ : M.Con) (a : Nat)
      → Base.RelFiber (H.action-relation {γ} {M.ε}
          (Basis.rank (Basis.I1 a) , Rel.I1 M.ε a) (M.eps {γ}))
          (M.tyOf {γ} (i1-head γ a))
    i1-head-member γ a = H.action-member {γ} {M.ε}
      (Basis.rank (Basis.I1 a) , Rel.I1 M.ε a)
      (At.I1 {M.ε} a) (M.eps {γ})
      (typed-graph-member {M.ε} {Basis.rank (Basis.I1 a)} (At.I1 {M.ε} a)
        (Rel.I1 M.ε a) (Recipes.I1Type {M.ε} a) (Rel.I1-member M.ε a)
        (Change.type-along {Γ = M.ε} {r = Basis.rank (Basis.I1 a)} {t = At.I1 {M.ε} a}
          {A = Types.I1Type {M.ε} a} {B = Recipes.I1Type {M.ε} a}
          (At.I1-type {M.ε} a) (Recipes.I1-agrees {M.ε} a)))

    i1-head-start : (γ : M.Con) (a : Nat)
      → ∥ NativeTyping.Beta (RawAtoms.I1 a) (body (i1-head γ a)) ∥₁
    i1-head-start γ a = PT.map
      (λ p → NativeTyping.beta-trans
        (NativeInversion.beta-path (sym (cong
          (R.replace (NativeSubstitution.sub-images (N.rawSub (M.eps {γ}))))
          (At.I1-code {M.ε} a)))) p)
      (Reindexing.Reindexing.term-sound action {γ} {M.ε} (At.I1 {M.ε} a) (M.eps {γ}))

  k-head : (γ : M.Con) (a b : Nat) → M.Tm γ
  k-head γ a b = M.subTm {γ} {M.ε} (Const.K {M.ε} a b) (M.eps {γ})
  i7-head : (γ : M.Con) (a b : Nat) → M.Tm γ
  i7-head γ a b = M.subTm {γ} {M.ε} (At.I7 {M.ε} a b) (M.eps {γ})

  abstract
    k-head-member : (γ : M.Con) (a b : Nat)
      → Base.RelFiber (H.action-relation {γ} {M.ε}
          (Raw.kRank a b , Rel.K M.ε a b) (M.eps {γ}))
          (M.tyOf {γ} (k-head γ a b))
    k-head-member γ a b = H.action-member {γ} {M.ε}
      (Raw.kRank a b , Rel.K M.ε a b)
      (Const.K {M.ε} a b) (M.eps {γ})
      (typed-graph-member {M.ε} {Raw.kRank a b} (Const.K {M.ε} a b)
        (Rel.K M.ε a b) (KD.KType {M.ε} a b) (Rel.K-member M.ε a b)
        (Change.type-along {Γ = M.ε} {r = Raw.kRank a b} {t = Const.K {M.ε} a b}
          {A = KP.KType {M.ε} a b} {B = KD.KType {M.ε} a b}
          (Const.K-type {M.ε} a b) (KD.agrees {M.ε} a b ∙ KPR.K-agrees {M.ε} a b)))
    k-head-start : (γ : M.Con) (a b : Nat)
      → ∥ NativeTyping.Beta (Raw.K a b) (body (k-head γ a b)) ∥₁
    k-head-start γ a b = PT.map
      (λ p → NativeTyping.beta-trans
        (NativeInversion.beta-path (sym (cong
          (R.replace (NativeSubstitution.sub-images (N.rawSub (M.eps {γ}))))
          (Const.K-code {M.ε} a b)))) p)
      (Reindexing.Reindexing.term-sound action {γ} {M.ε} (Const.K {M.ε} a b) (M.eps {γ}))

    i7-head-member : (γ : M.Con) (a b : Nat)
      → Base.RelFiber (H.action-relation {γ} {M.ε}
          (suc a , Rel.I7 M.ε a) (M.eps {γ}))
          (M.tyOf {γ} (i7-head γ a b))
    i7-head-member γ a b = H.action-member {γ} {M.ε}
      (suc a , Rel.I7 M.ε a)
      (At.I7 {M.ε} a b) (M.eps {γ})
      (typed-graph-member {M.ε} {suc a} (At.I7 {M.ε} a b)
        (Rel.I7 M.ε a) (Recipes.I7Type {M.ε} a) (Rel.I7-member M.ε a)
        (Change.type-along {Γ = M.ε} {r = suc a} {t = At.I7 {M.ε} a b}
          {A = Types.I7Type {M.ε} a} {B = Recipes.I7Type {M.ε} a}
          (At.I7-type {M.ε} a b) (Recipes.I7-agrees {M.ε} a)))
    i7-head-start : (γ : M.Con) (a b : Nat)
      → ∥ NativeTyping.Beta (RawAtoms.I7 a b) (body (i7-head γ a b)) ∥₁
    i7-head-start γ a b = PT.map
      (λ p → NativeTyping.beta-trans
        (NativeInversion.beta-path (sym (cong
          (R.replace (NativeSubstitution.sub-images (N.rawSub (M.eps {γ}))))
          (At.I7-code {M.ε} a b)))) p)
      (Reindexing.Reindexing.term-sound action {γ} {M.ε} (At.I7 {M.ε} a b) (M.eps {γ}))
    universe-body : (γ : M.Con) (b : Nat) → body (M.univ {γ} b) ≡ R.U b
    universe-body γ b = sym (Codes.El-code {γ} zero (M.univ {γ} b) (M.univ-type {γ} b))
      ∙ cong code (M.El-univ {γ} b) ∙ Codes.universe-code {γ} b

  i6-head : (γ : M.Con) (a b : Nat) → M.Tm γ
  i6-head γ a b = M.subTm {γ} {M.ε} (At.I6 {M.ε} a b) (M.eps {γ})

  abstract
    i6-head-member : (γ : M.Con) (a b : Nat)
      → Base.RelFiber (H.action-relation {γ} {M.ε}
          (1 , Rel.I6 M.ε a) (M.eps {γ}))
          (M.tyOf {γ} (i6-head γ a b))
    i6-head-member γ a b = H.action-member {γ} {M.ε}
      (1 , Rel.I6 M.ε a)
      (At.I6 {M.ε} a b) (M.eps {γ})
      (typed-graph-member {M.ε} {1} (At.I6 {M.ε} a b)
        (Rel.I6 M.ε a) (Types.I6Type {M.ε} a) (Rel.I6-member M.ε a)
        (At.I6-type {M.ε} a b))

    i6-head-start : (γ : M.Con) (a b : Nat)
      → ∥ NativeTyping.Beta (RawAtoms.I6 a b) (body (i6-head γ a b)) ∥₁
    i6-head-start γ a b = PT.map
      (λ p → NativeTyping.beta-trans
        (NativeInversion.beta-path (sym (cong
          (R.replace (NativeSubstitution.sub-images (N.rawSub (M.eps {γ}))))
          (At.I6-code {M.ε} a b)))) p)
      (Reindexing.Reindexing.term-sound action {γ} {M.ε} (At.I6 {M.ε} a b) (M.eps {γ}))

  p3-head : (γ : M.Con) (a b c : Nat) → M.Tm γ
  p3-head γ a b c = M.subTm {γ} {M.ε} (At.P3 {M.ε} a b c) (M.eps {γ})

  abstract
    p3-head-member : (γ : M.Con) (a b c : Nat)
      → Base.RelFiber (H.action-relation {γ} {M.ε}
          (1 , Rel.P3 M.ε a) (M.eps {γ}))
          (M.tyOf {γ} (p3-head γ a b c))
    p3-head-member γ a b c = H.action-member {γ} {M.ε}
      (1 , Rel.P3 M.ε a)
      (At.P3 {M.ε} a b c) (M.eps {γ})
      (typed-graph-member {M.ε} {1} (At.P3 {M.ε} a b c)
        (Rel.P3 M.ε a) (Types.P3Type {M.ε} a) (Rel.P3-member M.ε a)
        (At.P3-type {M.ε} a b c))

    p3-head-start : (γ : M.Con) (a b c : Nat)
      → ∥ NativeTyping.Beta (RawAtoms.P3 a b c) (body (p3-head γ a b c)) ∥₁
    p3-head-start γ a b c = PT.map
      (λ p → NativeTyping.beta-trans
        (NativeInversion.beta-path (sym (cong
          (R.replace (NativeSubstitution.sub-images (N.rawSub (M.eps {γ}))))
          (At.P3-code {M.ε} a b c)))) p)
      (Reindexing.Reindexing.term-sound action {γ} {M.ε} (At.P3 {M.ε} a b c) (M.eps {γ}))

  p-head : (γ : M.Con) (a b : Nat) → M.Tm γ
  p-head γ a b = M.subTm {γ} {M.ε} (Const.P {M.ε} a b) (M.eps {γ})
  abstract
    p-head-member : (γ : M.Con) (a b : Nat)
      → Base.RelFiber (H.action-relation {γ} {M.ε}
          (suc (suc a) , Rel.P M.ε a b) (M.eps {γ}))
          (M.tyOf {γ} (p-head γ a b))
    p-head-member γ a b = H.action-member {γ} {M.ε}
      (suc (suc a) , Rel.P M.ε a b)
      (Const.P {M.ε} a b) (M.eps {γ})
      (typed-graph-member {M.ε} {suc (suc a)} (Const.P {M.ε} a b)
        (Rel.P M.ε a b) (KPR.PType {M.ε} a b) (Rel.P-member M.ε a b)
        (Const.P-type {M.ε} a b ∙ cong (λ T → suc (suc a) , T) (sym (KPR.P-agrees {M.ε} a b))))
    p-head-start : (γ : M.Con) (a b : Nat)
      → ∥ NativeTyping.Beta (Raw.P a b) (body (p-head γ a b)) ∥₁
    p-head-start γ a b = PT.map
      (λ p → NativeTyping.beta-trans
        (NativeInversion.beta-path (sym (cong
          (R.replace (NativeSubstitution.sub-images (N.rawSub (M.eps {γ}))))
          (Const.P-code {M.ε} a b)))) p)
      (Reindexing.Reindexing.term-sound action {γ} {M.ε} (Const.P {M.ε} a b) (M.eps {γ}))

    fresh-member : {γ : M.Con} {r : Nat} (T : M.Ty γ r)
      → Base.RelFiber (r , Image.Image (Image.Singleton M.ty-isSet T)
          (λ U → M.subTy {M.ext γ T} {γ} U (Recipes.weak T)))
          (M.tyOf {M.ext γ T} (Opened.fresh T))
    fresh-member {γ} {r} T = subst
      (Base.RelFiber {M.ext γ T} (r , Image.Image (Image.Singleton M.ty-isSet T)
          (λ U → M.subTy {M.ext γ T} {γ} U (Recipes.weak T))))
      (sym (M.sndType (subst (M.Sub (M.ext γ T)) (sym refl) (M.id {M.ext γ T}))))
      (Base.ranked-pack (Image.Image (Image.Singleton M.ty-isSet T)
          (λ U → M.subTy {M.ext γ T} {γ} U (Recipes.weak T)))
        (M.subTy T (Recipes.weak T)) ∣ T , refl , refl ∣₁)

  abstract
    singleton-product-guard : ∀ {γ a b}
      (T : M.Ty γ a) (family : (V : M.Ty γ a) → M.Ty (M.ext γ V) b)
      (X : M.RankedTy γ)
      → RankedFiber (DepImage.Graph.relation (M.Pi {γ} {a} {b})
          (Image.Singleton M.ty-isSet T)
          (λ V p W → fst (Image.Singleton M.ty-isSet (family V) W))) X
      → X ≡ (max (suc a) b , M.Pi T (family T))
    singleton-product-guard {γ} {a} {b} T family X (e , p) =
      singleton-member-guard (M.Pi T (family T)) X
        (e , DepImage.Graph.Selected.canonical (M.Pi {γ} {a} {b})
          (Image.Singleton M.ty-isSet T)
          (λ V p W → fst (Image.Singleton M.ty-isSet (family V) W))
          M.ty-isSet (λ V W p q → p ∙ sym q) (T , refl)
          (λ V p → family V , refl) (λ V p W Z q r → q ∙ sym r) _ p)

  s-type : (γ : M.Con) (a b c : Nat) → M.Ty γ (Raw.sRank a b c)
  s-type γ a b c = N.ty {γ} {Raw.sRank a b c} (OriginalAtoms.SType (N.rawCon γ) a b c)
  abstract
    s-shape-agrees : (γ : M.Con) (a b c : Nat)
      → s-type γ a b c ≡ SD.Type.value γ a b c
    s-shape-agrees γ a b c = sym (SD.Agreement.original codes γ a b c)

  s-head : (γ : M.Con) (a b c : Nat) → M.Tm γ
  s-head γ a b c = M.subTm {γ} {M.ε} (fst (soriginal {M.ε} a b c)) (M.eps {γ})
  abstract
    s-head-start : (γ : M.Con) (a b c : Nat)
      → ∥ NativeTyping.Beta (Raw.S a b c) (body (s-head γ a b c)) ∥₁
    s-head-start γ a b c = PT.map
      (λ p → NativeTyping.beta-trans
        (NativeInversion.beta-path (sym (cong
          (R.replace (NativeSubstitution.sub-images (N.rawSub (M.eps {γ}))))
          (s-code {M.ε} a b c)))) p)
      (Reindexing.Reindexing.term-sound action {γ} {M.ε} (fst (soriginal {M.ε} a b c)) (M.eps {γ}))

  open DecoderGraph.Laws model decoder using (decode-sub-image; decode-sub-total; decode-sub-unique)

  classifier-direct-type : (γ : M.Con) (h : Basis.Atom) → M.Ty γ (Basis.rank h)
  classifier-direct-type γ (Basis.K a b) = KD.KType {γ} a b
  classifier-direct-type γ (Basis.P a b) = KPR.PType {γ} a b
  classifier-direct-type γ (Basis.S a b c) = SD.Type.value γ a b c
  classifier-direct-type γ (Basis.I1 a) = Recipes.I1Type {γ} a
  classifier-direct-type γ (Basis.I6 a b) = Types.I6Type {γ} a
  classifier-direct-type γ (Basis.I7 a b) = Recipes.I7Type {γ} a
  classifier-direct-type γ (Basis.P3 a b c) = Types.P3Type {γ} a

  abstract
    classifier-direct-code : (γ : M.Con) (h : Basis.Atom)
      → code (classifier-direct-type γ h) ≡ RawAtoms.classifier h
    classifier-direct-code γ (Basis.K a b) =
      cong code (KD.agrees {γ} a b ∙ KPR.K-agrees {γ} a b) ∙ KPCode.K-code {γ} a b
    classifier-direct-code γ (Basis.P a b) =
      cong code (KPR.P-agrees {γ} a b) ∙ KPCode.P-code {γ} a b
    classifier-direct-code γ (Basis.S a b c) = cong code (sym (s-shape-agrees γ a b c))
    classifier-direct-code γ (Basis.I1 a) = cong code (Recipes.I1-agrees {γ} a) ∙ TypesCode.I1-code {γ} a
    classifier-direct-code γ (Basis.I6 a b) = TypesCode.I6-code {γ} a
    classifier-direct-code γ (Basis.I7 a b) = cong code (Recipes.I7-agrees {γ} a) ∙ TypesCode.I7-code {γ} a
    classifier-direct-code γ (Basis.P3 a b c) = TypesCode.P3-code {γ} a

    classifier-target-equality : {h : Basis.Atom} {g : S.ClassifierGuard h}
      {t : S.Tm S.empty} {A : S.Ty S.empty (Basis.rank h)}
      → S.ClassifierTarget h g t A → A ≡ S.classifierType h g
    classifier-target-equality S.classifier-target = refl

  abstract
    k-classifier-target : {a b : Nat} {D : S.Ty S.empty (Raw.kRank a b)}
      → S.KClassifier a b D
      → S.ClassifierTarget (Basis.K a b) tt (S.classifier (Basis.K a b) tt) D
    k-classifier-target S.k-classifier = S.classifier-target

    p-classifier-target : {a b : Nat} {D : S.Ty S.empty (suc (suc a))}
      → S.PClassifier a b D
      → S.ClassifierTarget (Basis.P a b) tt (S.classifier (Basis.P a b) tt) D
    p-classifier-target S.p-classifier = S.classifier-target

    s-classifier-target : {a b c : Nat} {guards : S.Template.Guards a b c}
      {D : S.Ty S.empty (Raw.sRank a b c)}
      → S.SClassifier a b c guards D
      → S.ClassifierTarget (Basis.S a b c) guards
          (S.classifier (Basis.S a b c) guards) D
    s-classifier-target S.s-classifier = S.classifier-target

  native-fresh : ∀ {γ a} (T : M.Ty γ a) → M.Tm (M.ext γ T)
  native-fresh {γ} {a} T = M.sndS {M.ext γ T} {γ} {a} {T}
    (subst (M.Sub (M.ext γ T)) refl (M.id {M.ext γ T}))
  native-weak : ∀ {γ a} (T : M.Ty γ a) → M.Sub (M.ext γ T) γ
  native-weak {γ} {a} T = M.fstS {M.ext γ T} {γ} {a} {T}
    (subst (M.Sub (M.ext γ T)) refl (M.id {M.ext γ T}))
  native-extend : ∀ {γ a n} (T : M.Ty γ a) → (FS.Fin n → M.Tm γ)
    → FS.Fin (suc n) → M.Tm (M.ext γ T)
  native-extend {γ} {a} T ν i = St.fin-cases (λ _ → M.Tm (M.ext γ T)) i
    (native-fresh T) (λ j → M.subTm {M.ext γ T} {γ} (ν j) (native-weak T))
  abstract
    native-extension-code : ∀ {γ a n} (T : M.Ty γ a) (ν : FS.Fin n → M.Tm γ)
      → (λ i → body (native-extend T ν i)) ≡ R.liftSubstitution (λ i → body (ν i))
    native-extension-code {γ} {a} T ν = funExt (λ i → St.fin-cases
      (λ i → body (native-extend T ν i) ≡ R.liftSubstitution (λ j → body (ν j)) i) i
      (cong (λ σ → body (M.sndS {M.ext γ T} {γ} {a} {T} σ))
        (substRefl {B = M.Sub (M.ext γ T)} (M.id {M.ext γ T})) ∙ Codes.q-code T)
      (λ j → cong (λ σ → body (M.subTm {M.ext γ T} {γ} (ν j) (M.fstS {M.ext γ T} {γ} {a} {T} σ)))
        (substRefl {B = M.Sub (M.ext γ T)} (M.id {M.ext γ T})) ∙ Codes.weaken-body T (ν j)))

  module Witnesses
    (ConGraph : S.Con → M.Con → hProp lzero)
    (TyGraph : ∀ {Γ r} (A : S.Ty Γ r) (γ : M.Con)
      → fst (ConGraph Γ γ) → M.Ty γ r → hProp lzero)
    (RankedGraph : ∀ {Γ} → S.RankedTy Γ → (γ : M.Con)
      → fst (ConGraph Γ γ) → M.RankedTy γ → Set) where

    record TypeMember {Γ : S.Con} {r : Nat} (A : S.Ty Γ r)
      (γ : M.Con) (w : fst (ConGraph Γ γ)) (T : M.Ty γ r) : Set where
      constructor type-member
      field
        membership : fst (TyGraph {Γ} {r} A γ w T)

    record TermMember {Γ : S.Con} (t : S.Tm Γ) (γ : M.Con)
      (w : fst (ConGraph Γ γ)) (T : M.Tm γ) : Set where
      constructor term-member
      field
        membership : RankedGraph (S.tyOf t) γ w (M.tyOf {γ} T)

  module NativeKTail (γ : M.Con) (a b : Nat) where
    module K = KPTypes.Types.KTemplate SD.adapted γ a b
    module O = Structure.Structure SD.adapted
    γA = M.ext γ (M.universe a)
    γAB = M.ext γA (M.universe b)
    γABx = M.ext γAB K.A₁
    γABxy = M.ext γABx K.B₂
    V = O.varEl {Γ = γ} a
    Vx = M.subTy {γABx} {γAB} K.A₁ (O.wk {γAB} K.A₁)
    proof : fst (Image.Image
      (Image.Image
        (Image.Image (Image.Singleton M.ty-isSet V)
          (λ W → M.subTy {γAB} {γA} W (O.wk {γA} (M.universe {γA} b))))
        (λ W → M.subTy {γABx} {γAB} W (O.wk {γAB} K.A₁)))
      (λ W → M.subTy {γABxy} {γABx} W (O.wk {γABx} K.B₂)) K.result)
    proof = ∣ Vx , ∣ K.A₁ , ∣ V , refl , refl ∣₁ , refl ∣₁ , refl ∣₁

  module NativeI1Tail (γ : M.Con) (a : Nat) where
    module O = Structure.Structure SD.adapted
    γA = M.ext γ (M.universe a)
    V = O.varEl {Γ = γ} a
    γAx = M.ext γA V
    proof : fst (Image.Image (Image.Singleton M.ty-isSet V)
      (λ W → M.subTy {γAx} {γA} W (O.wk {γA} V))
      (DirectStages.Stages.tail model decoder application γ (Basis.I1 a)))
    proof = ∣ V , refl , refl ∣₁

  mutual
    ConGraph : S.Con → M.Con → hProp lzero
    TyGraph : ∀ {Γ r} (A : S.Ty Γ r) (γ : M.Con)
      → fst (ConGraph Γ γ) → M.Ty γ r → hProp lzero

    Env : S.Con → Set
    Env Γ = Σ M.Con (λ γ → fst (ConGraph Γ γ))
    totalCon : (Γ : S.Con) → Env Γ
    uniqueCon : (Γ : S.Con) → Image.Functional (ConGraph Γ)
    env-unique : (Γ : S.Con) → isProp (Env Γ)
    SubValue : S.Con → M.Con → Set
    SubValue Δ γ = Σ (Env Δ) (λ δ → M.Sub γ (fst δ))

    Total : ∀ {Γ r} (γ : M.Con) (w : fst (ConGraph Γ γ)) (A : S.Ty Γ r) → Set
    Total γ w A = Σ (M.Ty γ _) (λ T → fst (TyGraph A γ w T))
    totalTy : ∀ {Γ r} (γ : M.Con) (w : fst (ConGraph Γ γ)) (A : S.Ty Γ r) → Total γ w A
    recTy : ∀ {Γ r} (γ : M.Con) → fst (ConGraph Γ γ) → S.Ty Γ r → M.Ty γ r
    recTy γ w A = fst (totalTy γ w A)
    Unique : ∀ {Γ r} (γ : M.Con) (w : fst (ConGraph Γ γ)) (A : S.Ty Γ r) → Set
    Unique γ w A = Image.Functional (TyGraph A γ w)
    uniqueTy : ∀ {Γ r} (γ : M.Con) (w : fst (ConGraph Γ γ)) (A : S.Ty Γ r) → Unique γ w A

    recSub : ∀ {Γ Δ} (γ : M.Con) → fst (ConGraph Γ γ) → S.Sub Γ Δ
      → Σ (Σ M.Con (λ δ → fst (ConGraph Δ δ))) (λ δ → M.Sub γ (fst δ))
    recTm : ∀ {Γ} (γ : M.Con) → fst (ConGraph Γ γ) → S.Tm Γ → M.Tm γ

    extended : ∀ {Γ a} (γ : M.Con) (w : fst (ConGraph Γ γ)) (sD : S.Ty Γ a) → fst (ConGraph (S.ext Γ sD) (M.ext γ (recTy γ w sD)))
    extended {Γ} γ w sD = extend-env Γ sD γ w (recTy γ w sD) (snd (totalTy γ w sD))
    fresh-body : ∀ {Γ a} (γ : M.Con) (w : fst (ConGraph Γ γ)) (sD : S.Ty Γ a)
      → body (recTm (M.ext γ (recTy γ w sD)) (extended γ w sD) (S.q sD)) ≡ R.var FS.fzero
    old-body : ∀ {Γ a} (γ : M.Con) (w : fst (ConGraph Γ γ)) (sD : S.Ty Γ a) (t : S.Tm Γ)
      → body (recTm (M.ext γ (recTy γ w sD)) (extended γ w sD) (S.subTm t (S.wk sD)))
        ≡ R.shift (body (recTm γ w t))
    environment-extension : ∀ {n Γ a} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (ν : FS.Fin n → S.Tm Γ) (sD : S.Ty Γ a)
      → (λ i → body (recTm (M.ext γ (recTy γ w sD)) (extended γ w sD) (S.extendEnv ν sD i)))
        ≡ R.liftSubstitution (λ i → body (recTm γ w (ν i)))
    literal-sound : ∀ {Γ a} {sD : S.Ty Γ a} {f : S.Tm Γ} {b : S.Tm (S.ext Γ sD)}
      (γ : M.Con) (w : fst (ConGraph Γ γ)) → S.LiteralImage sD f b
      → ∥ NativeTyping.Beta (body (recTm γ w f))
          (R.lam (code (recTy γ w sD))
            (body (recTm (M.ext γ (recTy γ w sD)) (extended γ w sD) b))) ∥₁
    image-equation : ∀ {Γ a} {sD : S.Ty Γ a} {f g : S.Tm Γ} {b c : S.Tm (S.ext Γ sD)}
      (γ : M.Con) (w : fst (ConGraph Γ γ))
      → S.LiteralImage sD f b → S.LiteralImage sD g c → b ≡ c → recTm γ w f ≡ recTm γ w g
    rebuild-equation : (γ : M.Con) (w : fst (ConGraph S.empty γ))
      (h : Ann.CatalogueAtom) (g : S.AtomGuard h) (f v : S.Tm S.empty)
      → S.FixedHead h g f → S.Rep S.emptyEnv (Canonical.canonical h) v
      → recTm γ w f ≡ recTm γ w v

    represented-equation : ∀ {n Γ} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (ν : FS.Fin n → S.Tm Γ) (A B : Syntax.Code n) (t u : S.Tm Γ)
      → S.Rep ν A t → S.Rep ν B u → SourceEquality._≈_ (Pattern.erase A) (Pattern.erase B)
      → recTm γ w t ≡ recTm γ w u

    head-agreement : (γ : M.Con) (w : fst (ConGraph S.empty γ))
      (h : Ann.CatalogueAtom) (g : S.AtomGuard h) → recTm γ w (S.atomTerm h g) ≡ point γ h
    atom-representation : ∀ {n Γ} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (μ : FS.Fin n → M.Tm γ) (h : Ann.CatalogueAtom) (g : S.AtomGuard h)
      → Representation.Meaning μ (Syntax.atom h) (recTm γ w (S.subTm (S.atomTerm h g) S.eps))
    head-code : (γ : M.Con) (w : fst (ConGraph S.empty γ))
      (h : Ann.CatalogueAtom) (g : S.AtomGuard h)
      → body (recTm γ w (S.atomTerm h g)) ≡ Runtime.expand (BracketRaw.atom-code h)
    fixed-head-code : (γ : M.Con) (w : fst (ConGraph S.empty γ))
      (h : Ann.CatalogueAtom) (g : S.AtomGuard h) (f : S.Tm S.empty)
      → S.FixedHead h g f → body (recTm γ w f) ≡ Runtime.expand (BracketRaw.atom-code h)
    rep-sound : ∀ {n Γ} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (ν : FS.Fin n → S.Tm Γ) (A : Syntax.Code n) (t : S.Tm Γ)
      → S.Rep ν A t → Representation.Meaning (λ i → recTm γ w (ν i)) A (recTm γ w t)
    rep-sound-at : ∀ {n Γ} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (ν : FS.Fin n → S.Tm Γ) (A : Syntax.Code n) (t : S.Tm Γ)
      → S.Rep ν A t → (μ : FS.Fin n → M.Tm γ)
      → ((i : FS.Fin n) → Representation.Meaning μ (Syntax.var i) (recTm γ w (ν i)))
      → Representation.Meaning μ A (recTm γ w t)
    RankedGraph : ∀ {Γ} → S.RankedTy Γ → (γ : M.Con) → fst (ConGraph Γ γ) → M.RankedTy γ → Set
    RankedGraph (r , A) γ w X = RankedFiber (TyGraph A γ w) X
    source-relation : ∀ {Γ} → S.RankedTy Γ → (γ : M.Con) → fst (ConGraph Γ γ) → Base.Relation γ
    source-relation (r , A) γ w = r , TyGraph A γ w
    classifier : ∀ {Γ} (γ : M.Con) → fst (ConGraph Γ γ) → S.Tm Γ → Base.Relation γ
    classifier-coherence : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) (t : S.Tm Γ)
      → classifier γ w t ≡ source-relation (S.tyOf t) γ w
    classifier-member : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) (t : S.Tm Γ)
      → Base.RelFiber (classifier γ w t) (M.tyOf {γ} (recTm γ w t))
    graph-type : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) (t : S.Tm Γ)
      → RankedGraph (S.tyOf t) γ w (M.tyOf {γ} (recTm γ w t))
    pair-guard : ∀ {Γ Δ r} (γ : M.Con) (w : fst (ConGraph Γ γ)) (A : S.Ty Δ r)
      (σ : S.Sub Γ Δ) (t : S.Tm Γ) → S.tyOf t ≡ (r , S.subTy A σ)
      → M.tyOf {γ} (recTm γ w t) ≡ (r , M.subTy {γ} {fst (fst (recSub γ w σ))}
          (recTy (fst (fst (recSub γ w σ))) (snd (fst (recSub γ w σ))) A) (snd (recSub γ w σ)))
    argument-guard : ∀ {Γ r} (γ : M.Con) (w : fst (ConGraph Γ γ)) (A : S.Ty Γ r)
      (x : S.Tm Γ) → S.tyOf x ≡ (r , S.subTy A S.id)
      → M.tyOf {γ} (recTm γ w x) ≡ (r , M.subTy {γ} {γ} (recTy γ w A) (M.id {γ}))

    native-reindexed-graph-type : ∀ {Δ} (δ : M.Con) (v : fst (ConGraph Δ δ))
      (t : S.Tm Δ) {γ : M.Con} (ν : M.Sub γ δ)
      → Base.RelFiber (H.action-relation {γ} {δ} (source-relation (S.tyOf t) δ v) ν)
          (M.tyOf {γ} (M.subTm {γ} {δ} (recTm δ v t) ν))
    reindexed-graph-type : ∀ {Γ Δ} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (t : S.Tm Δ) (σ : S.Sub Γ Δ)
      → Base.RelFiber (H.action-relation {γ} {fst (fst (recSub γ w σ))}
          (source-relation (S.tyOf t) (fst (fst (recSub γ w σ))) (snd (fst (recSub γ w σ))))
          (snd (recSub γ w σ)))
          (M.tyOf {γ} (M.subTm {γ} {fst (fst (recSub γ w σ))}
            (recTm (fst (fst (recSub γ w σ))) (snd (fst (recSub γ w σ))) t) (snd (recSub γ w σ))))
    pair-comp-guard : ∀ {Γ Δ Θ r} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (A : S.Ty Θ r) (σ : S.Sub Δ Θ) (t : S.Tm Δ) (τ : S.Sub Γ Δ)
      → S.tyOf (S.subTm t τ) ≡ (r , S.subTy A (S.comp σ τ))
      → M.tyOf {γ} (M.subTm {γ} {fst (fst (recSub γ w τ))}
          (recTm (fst (fst (recSub γ w τ))) (snd (fst (recSub γ w τ))) t) (snd (recSub γ w τ)))
        ≡ (r , M.subTy {γ} {fst (fst (recSub (fst (fst (recSub γ w τ))) (snd (fst (recSub γ w τ))) σ))}
          (recTy (fst (fst (recSub (fst (fst (recSub γ w τ))) (snd (fst (recSub γ w τ))) σ)))
            (snd (fst (recSub (fst (fst (recSub γ w τ))) (snd (fst (recSub γ w τ))) σ))) A)
          (M.comp (snd (recSub (fst (fst (recSub γ w τ))) (snd (fst (recSub γ w τ))) σ)) (snd (recSub γ w τ))))
    reindexed-argument-guard : ∀ {Γ Δ c} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (D : S.Ty Γ c) (x : S.Tm Δ) (σ : S.Sub Γ Δ)
      → S.tyOf (S.subTm x σ) ≡ (c , S.subTy D S.id)
      → M.tyOf {γ} (M.subTm {γ} {fst (fst (recSub γ w σ))}
          (recTm (fst (fst (recSub γ w σ))) (snd (fst (recSub γ w σ))) x) (snd (recSub γ w σ)))
          ≡ (c , M.subTy {γ} {γ} (recTy γ w D) (M.id {γ}))
    application-substitution : ∀ {Γ Δ a b c d} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (A : S.Ty Δ a) (B : S.Ty (S.ext Δ A) b) (f x : S.Tm Δ)
      (pf : S.tyOf f ≡ (max (suc a) b , S.Pi A B))
      (px : S.tyOf x ≡ (a , S.subTy A S.id)) (σ : S.Sub Γ Δ)
      (D : S.Ty Γ c) (E : S.Ty (S.ext Γ D) d)
      (qf : S.tyOf (S.subTm f σ) ≡ (max (suc c) d , S.Pi D E))
      (qx : S.tyOf (S.subTm x σ) ≡ (c , S.subTy D S.id))
      → M.subTm {γ} {fst (fst (recSub γ w σ))}
          (Ap.apply {fst (fst (recSub γ w σ))}
            (recTm (fst (fst (recSub γ w σ))) (snd (fst (recSub γ w σ))) f)
            (recTm (fst (fst (recSub γ w σ))) (snd (fst (recSub γ w σ))) x)) (snd (recSub γ w σ))
        ≡ Ap.apply {γ}
          (M.subTm {γ} {fst (fst (recSub γ w σ))}
            (recTm (fst (fst (recSub γ w σ))) (snd (fst (recSub γ w σ))) f) (snd (recSub γ w σ)))
          (M.subTm {γ} {fst (fst (recSub γ w σ))}
            (recTm (fst (fst (recSub γ w σ))) (snd (fst (recSub γ w σ))) x) (snd (recSub γ w σ)))

    graph-guard : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) (r : Nat) (t : S.Tm Γ)
      → S.tyOf t ≡ (zero , S.U r) → M.tyOf {γ} (recTm γ w t) ≡ (zero , M.universe {γ} r)
    reindexed-guard : ∀ {Γ Δ} (γ : M.Con) (w : fst (ConGraph Γ γ)) (r : Nat) (t : S.Tm Δ) (σ : S.Sub Γ Δ)
      → S.tyOf (S.subTm t σ) ≡ (zero , S.U r)
      → M.tyOf {γ} (M.subTm {γ} {fst (fst (recSub γ w σ))}
          (recTm (fst (fst (recSub γ w σ))) (snd (fst (recSub γ w σ))) t) (snd (recSub γ w σ)))
          ≡ (zero , M.universe {γ} r)

    K-native-type : (γ : M.Con) (w : fst (ConGraph S.empty γ)) (a b : Nat)
      (A : S.Ty S.empty (Raw.kRank a b)) (c : S.KClassifier a b A)
      (T : M.Ty γ (Raw.kRank a b)) → fst (TyGraph A γ w T)
      → M.tyOf {γ} (Const.K {γ} a b) ≡ (Raw.kRank a b , T)
    P-native-type : (γ : M.Con) (w : fst (ConGraph S.empty γ)) (a b : Nat)
      (A : S.Ty S.empty (suc (suc a))) (c : S.PClassifier a b A)
      (T : M.Ty γ (suc (suc a))) → fst (TyGraph A γ w T)
      → M.tyOf {γ} (Const.P {γ} a b) ≡ (suc (suc a) , T)

    tuple-run : ∀ {Δ γ n} {rs : St.Ranks n} (ts : S.Catalogue.Telescope Δ rs)
      → Σ (Σ M.Con (λ δ → fst (ConGraph (S.Catalogue.end ts) δ))) (λ δ → M.Sub γ (fst δ)) → M.Tm γ → M.Tm γ
    stage-head : (γ : M.Con) (s : St.Scheme) → M.Tm γ

    full-exposure-value : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (h : Basis.Atom) (g : S.ClassifierGuard h) (e : FS.Fin (suc (St.arity h)))
      (σ : S.FullTuple h g e Γ) (ds : S.FullArgs h g e σ)
      (t : S.Tm Γ) (p : S.tyOf t ≡ (zero , S.U (St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e)))
      (A : S.Ty Γ (St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e))
      → S.FullTarget h g e σ ds t A
      → (θ : S.Con) → S.FullContext h g e θ
      → S.Catalogue.TupleChildren (S.Catalogue.prefix (S.Catalogue.fixed h g) e) σ (S.subTm (S.exposure (St.full h e) g) S.eps) ds
      → D.decode {γ} (St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e) (recTm γ w t) ≡ recTy γ w A

    full-exposure-point : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (h : Basis.Atom) (g : S.ClassifierGuard h) (e : FS.Fin (suc (St.arity h)))
      (σ : S.FullTuple h g e Γ) (ds : S.FullArgs h g e σ)
      (t : S.Tm Γ) (p : S.tyOf t ≡ (zero , S.U (St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e)))
      (A : S.Ty Γ (St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e))
      → S.FullTarget h g e σ ds t A
      → S.Catalogue.TupleChildren (S.Catalogue.prefix (S.Catalogue.fixed h g) e) σ (S.subTm (S.exposure (St.full h e) g) S.eps) ds
      → recTm γ w t ≡ tuple-run (S.Catalogue.prefix (S.Catalogue.fixed h g) e) (recSub γ w σ) (stage-head γ (St.full h e))

    full-exposure-at : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (h : Basis.Atom) (g : S.ClassifierGuard h) (e : FS.Fin (suc (St.arity h)))
      (σ : S.FullTuple h g e Γ) (ds : S.FullArgs h g e σ)
      (t : S.Tm Γ) (p : S.tyOf t ≡ (zero , S.U (St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e)))
      (A : S.Ty Γ (St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e))
      → S.FullTarget h g e σ ds t A
      → (θ : S.Con) → S.FullContext h g e θ
      → S.Catalogue.TupleChildren (S.Catalogue.prefix (S.Catalogue.fixed h g) e) σ (S.subTm (S.exposure (St.full h e) g) S.eps) ds
      → isProp (Env θ)
      → (V : M.Tm γ) → V ≡ tuple-run (S.Catalogue.prefix (S.Catalogue.fixed h g) e) (recSub γ w σ) (stage-head γ (St.full h e))
      → M.tyOf {γ} V ≡ (zero , M.universe {γ} (St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e))
      → (T : M.Ty γ (St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e)) → fst (TyGraph A γ w T)
      → Image.Functional (TyGraph A γ w)
      → D.decode {γ} (St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e) V ≡ T

    sort-exposure-value : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (h : Basis.Atom) (g : S.ClassifierGuard h) (k : FS.Fin (suc (St.arity h)))
      (e : FS.Fin (suc (St.index k))) (d : Nat)
      (σ : S.SortTuple h g k e Γ) (ds : S.SortArgs h g k e d σ)
      (t : S.Tm Γ) (p : S.tyOf t ≡ (zero , S.U (St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e)))
      (A : S.Ty Γ (St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e))
      → S.SortTarget h g k e d σ ds t A
      → (θ : S.Con) → S.SortContext h g k e θ
      → S.Catalogue.TupleChildren (S.Catalogue.prefix (S.Catalogue.prefix (S.Catalogue.fixed h g) k) e) σ (S.subTm (S.exposure (St.sort-tail h k e d) g) S.eps) ds
      → D.decode {γ} (St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e) (recTm γ w t) ≡ recTy γ w A

    sort-exposure-point : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (h : Basis.Atom) (g : S.ClassifierGuard h) (k : FS.Fin (suc (St.arity h)))
      (e : FS.Fin (suc (St.index k))) (d : Nat)
      (σ : S.SortTuple h g k e Γ) (ds : S.SortArgs h g k e d σ)
      (t : S.Tm Γ) (p : S.tyOf t ≡ (zero , S.U (St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e)))
      (A : S.Ty Γ (St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e))
      → S.SortTarget h g k e d σ ds t A
      → S.Catalogue.TupleChildren (S.Catalogue.prefix (S.Catalogue.prefix (S.Catalogue.fixed h g) k) e) σ (S.subTm (S.exposure (St.sort-tail h k e d) g) S.eps) ds
      → recTm γ w t ≡ tuple-run (S.Catalogue.prefix (S.Catalogue.prefix (S.Catalogue.fixed h g) k) e) (recSub γ w σ) (stage-head γ (St.sort-tail h k e d))

    sort-exposure-at : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (h : Basis.Atom) (g : S.ClassifierGuard h) (k : FS.Fin (suc (St.arity h)))
      (e : FS.Fin (suc (St.index k))) (d : Nat)
      (σ : S.SortTuple h g k e Γ) (ds : S.SortArgs h g k e d σ)
      (t : S.Tm Γ) (p : S.tyOf t ≡ (zero , S.U (St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e)))
      (A : S.Ty Γ (St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e))
      → S.SortTarget h g k e d σ ds t A
      → (θ : S.Con) → S.SortContext h g k e θ
      → S.Catalogue.TupleChildren (S.Catalogue.prefix (S.Catalogue.prefix (S.Catalogue.fixed h g) k) e) σ (S.subTm (S.exposure (St.sort-tail h k e d) g) S.eps) ds
      → isProp (Env θ)
      → (V : M.Tm γ) → V ≡ tuple-run (S.Catalogue.prefix (S.Catalogue.prefix (S.Catalogue.fixed h g) k) e) (recSub γ w σ) (stage-head γ (St.sort-tail h k e d))
      → M.tyOf {γ} V ≡ (zero , M.universe {γ} (St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e))
      → (T : M.Ty γ (St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e)) → fst (TyGraph A γ w T)
      → Image.Functional (TyGraph A γ w)
      → D.decode {γ} (St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e) V ≡ T

    domain-exposure-value : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (h : Basis.Atom) (g : S.ClassifierGuard h) (j : FS.Fin (St.arity h))
      (e : FS.Fin (suc (St.index j)))
      (σ : S.DomainTuple h g j e Γ) (ds : S.DomainArgs h g j e σ)
      (t : S.Tm Γ) (p : S.tyOf t ≡ (zero , S.U (St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j) (St.domain-rank (St.domain-ranks h) j) e)))
      (A : S.Ty Γ (St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j) (St.domain-rank (St.domain-ranks h) j) e))
      → S.DomainTarget h g j e σ ds t A
      → (θ : S.Con) → S.DomainContext h g j e θ
      → S.Catalogue.TupleChildren (S.Catalogue.prefix (S.Catalogue.domain-telescope (S.Catalogue.fixed h g) j) e) σ (S.subTm (S.exposure (St.domain-prefix h j e) g) S.eps) ds
      → D.decode {γ} (St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j) (St.domain-rank (St.domain-ranks h) j) e) (recTm γ w t) ≡ recTy γ w A

    domain-exposure-point : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (h : Basis.Atom) (g : S.ClassifierGuard h) (j : FS.Fin (St.arity h))
      (e : FS.Fin (suc (St.index j)))
      (σ : S.DomainTuple h g j e Γ) (ds : S.DomainArgs h g j e σ)
      (t : S.Tm Γ) (p : S.tyOf t ≡ (zero , S.U (St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j) (St.domain-rank (St.domain-ranks h) j) e)))
      (A : S.Ty Γ (St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j) (St.domain-rank (St.domain-ranks h) j) e))
      → S.DomainTarget h g j e σ ds t A
      → S.Catalogue.TupleChildren (S.Catalogue.prefix (S.Catalogue.domain-telescope (S.Catalogue.fixed h g) j) e) σ (S.subTm (S.exposure (St.domain-prefix h j e) g) S.eps) ds
      → recTm γ w t ≡ tuple-run (S.Catalogue.prefix (S.Catalogue.domain-telescope (S.Catalogue.fixed h g) j) e) (recSub γ w σ) (stage-head γ (St.domain-prefix h j e))

    domain-exposure-at : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (h : Basis.Atom) (g : S.ClassifierGuard h) (j : FS.Fin (St.arity h))
      (e : FS.Fin (suc (St.index j)))
      (σ : S.DomainTuple h g j e Γ) (ds : S.DomainArgs h g j e σ)
      (t : S.Tm Γ) (p : S.tyOf t ≡ (zero , S.U (St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j) (St.domain-rank (St.domain-ranks h) j) e)))
      (A : S.Ty Γ (St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j) (St.domain-rank (St.domain-ranks h) j) e))
      → S.DomainTarget h g j e σ ds t A
      → (θ : S.Con) → S.DomainContext h g j e θ
      → S.Catalogue.TupleChildren (S.Catalogue.prefix (S.Catalogue.domain-telescope (S.Catalogue.fixed h g) j) e) σ (S.subTm (S.exposure (St.domain-prefix h j e) g) S.eps) ds
      → isProp (Env θ)
      → (V : M.Tm γ) → V ≡ tuple-run (S.Catalogue.prefix (S.Catalogue.domain-telescope (S.Catalogue.fixed h g) j) e) (recSub γ w σ) (stage-head γ (St.domain-prefix h j e))
      → M.tyOf {γ} V ≡ (zero , M.universe {γ} (St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j) (St.domain-rank (St.domain-ranks h) j) e))
      → (T : M.Ty γ (St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j) (St.domain-rank (St.domain-ranks h) j) e)) → fst (TyGraph A γ w T)
      → Image.Functional (TyGraph A γ w)
      → D.decode {γ} (St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j) (St.domain-rank (St.domain-ranks h) j) e) V ≡ T

    classifier-direct-member : (γ : M.Con) (w : fst (ConGraph S.empty γ))
      (h : Basis.Atom) (g : S.ClassifierGuard h)
      → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) (S.classifierType h g) γ w
          (classifier-direct-type γ h)
    classifier-native-agrees : (γ : M.Con) (w : fst (ConGraph S.empty γ))
      (h : Basis.Atom) (g : S.ClassifierGuard h) (t : S.Tm S.empty)
      (A : S.Ty S.empty (Basis.rank h)) → S.ClassifierTarget h g t A
      → (T : M.Ty γ (Basis.rank h)) → fst (TyGraph A γ w T)
      → T ≡ classifier-direct-type γ h
    classifier-native-code : (γ : M.Con) (w : fst (ConGraph S.empty γ))
      (h : Basis.Atom) (g : S.ClassifierGuard h) (t : S.Tm S.empty)
      (A : S.Ty S.empty (Basis.rank h)) → S.ClassifierTarget h g t A
      → (T : M.Ty γ (Basis.rank h)) → fst (TyGraph A γ w T)
      → code T ≡ RawAtoms.classifier h
    classifier-native-body : (γ : M.Con) (w : fst (ConGraph S.empty γ))
      (h : Basis.Atom) (g : S.ClassifierGuard h) (t : S.Tm S.empty)
      (A : S.Ty S.empty (Basis.rank h)) → S.ClassifierTarget h g t A
      → body (recTm γ w t) ≡ RawAtoms.classifier h
    classifier-value : (γ : M.Con) (w : fst (ConGraph S.empty γ))
      (h : Basis.Atom) (g : S.ClassifierGuard h) (t : S.Tm S.empty)
      (p : S.tyOf t ≡ (zero , S.U (Basis.rank h)))
      (A : S.Ty S.empty (Basis.rank h)) → S.ClassifierTarget h g t A
      → D.decode {γ} (Basis.rank h) (recTm γ w t) ≡ recTy γ w A

    stage-type : (γ : M.Con) (s : St.Scheme) → M.Ty γ (S.Catalogue.scheme-rank s)
    exposure-actual-graph : (γ : M.Con) (w : fst (ConGraph S.empty γ))
      (s : St.Scheme) (g : S.Catalogue.Guard s)
      (D : S.Ty S.empty (S.Catalogue.scheme-rank s))
      → S.ExposureClassifier s g D
      → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) D γ w (stage-type γ s)
    exposure-actual-member : (γ : M.Con) (w : fst (ConGraph S.empty γ))
      (s : St.Scheme) (g : S.Catalogue.Guard s)
      (D : S.Ty S.empty (S.Catalogue.scheme-rank s))
      → S.ExposureClassifier s g D
      → RankedGraph (S.Catalogue.scheme-rank s , D) γ w
          (M.tyOf {γ} (fst (stageOriginal {γ} s)))
    exposure-member : (γ : M.Con) (w : fst (ConGraph S.empty γ))
      (s : St.Scheme) (g : S.Catalogue.Guard s)
      → RankedGraph (S.Catalogue.scheme-rank s , S.Catalogue.scheme-type s g) γ w
        (M.tyOf {γ} (fst (stageOriginal {γ} s)))

    code-reflection : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) (r : Nat) (t u : S.Tm Γ)
      (pt : S.tyOf t ≡ (zero , S.U r)) (pu : S.tyOf u ≡ (zero , S.U r))
      → S.El r t pt ≡ S.El r u pu → recTm γ w t ≡ recTm γ w u

    ap-member : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) {f : S.Tm Γ}
      (x : S.Tm Γ) (d : S.Ap f x) (F : M.Tm γ)
      → RankedGraph (S.tyOf f) γ w (M.tyOf {γ} F)
      → RankedGraph (S.apTy d) γ w (M.tyOf {γ} (Ap.apply {γ} F (recTm γ w x)))
    ap-chain : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) {f : S.Tm Γ}
      (x : S.Tm Γ) (d : S.Ap f x) (F : M.Tm γ)
      → RankedGraph (S.tyOf f) γ w (M.tyOf {γ} F)
      → (k : Nat) (xs : FS.Fin k → M.Tm γ) (out : M.Tm γ)
      → Chain.Chain k (Ap.apply {γ} F (recTm γ w x)) xs out
      → Chain.Chain (suc k) F (λ i → R.caseFin i (recTm γ w x) xs) out
    i1-value : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) (a : Nat)
      (sp : S.Spine (S.subTm (S.I1 a) (S.eps {Γ = Γ})) 1)
      (x : S.Tm Γ) (dx : S.Ap (S.run sp) x)
      → Ap.apply {γ}
          (Ap.apply {γ} (i1-head γ a) (recTm γ w (fst (snd (S.spineData sp)))))
          (recTm γ w x) ≡ recTm γ w x

    i1-equation : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) (a : Nat)
      (sp : S.Spine (S.subTm (S.I1 a) (S.eps {Γ = Γ})) 1)
      (x : S.Tm Γ) (dx : S.Ap (S.run sp) x) (p : S.apTy dx ≡ S.tyOf x)
      (u v : S.Tm Γ) → S.I1Target a sp x dx p u v
      → recTm γ w u ≡ recTm γ w v

    k-value : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) (a b : Nat)
      (sp : S.Spine (S.subTm (S.K-atom a b) (S.eps {Γ = Γ})) 2)
      (x y : S.Tm Γ) (dx : S.Ap (S.run sp) x) (dy : S.Ap (S.runAp dx) y)
      → Ap.apply {γ} (Ap.apply {γ}
          (Ap.apply {γ} (Ap.apply {γ} (k-head γ a b)
            (recTm γ w (fst (snd (S.spineData (fst (S.spineData sp)))))))
            (recTm γ w (fst (snd (S.spineData sp))))) (recTm γ w x)) (recTm γ w y)
        ≡ recTm γ w x
    k-equation : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) (a b : Nat)
      (sp : S.Spine (S.subTm (S.K-atom a b) (S.eps {Γ = Γ})) 2)
      (x y : S.Tm Γ) (dx : S.Ap (S.run sp) x) (dy : S.Ap (S.runAp dx) y)
      (p : S.apTy dy ≡ S.tyOf x) (u v : S.Tm Γ) → S.KTarget a b sp x y dx dy p u v
      → recTm γ w u ≡ recTm γ w v
    i7-value : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) (a b : Nat)
      (sp : S.Spine (S.subTm (S.I7 a b) (S.eps {Γ = Γ})) 1)
      (x : S.Tm Γ) (dx : S.Ap (S.run sp) x)
      → Ap.apply {γ} (Ap.apply {γ} (i7-head γ a b)
          (recTm γ w (fst (snd (S.spineData sp))))) (recTm γ w x) ≡ M.univ {γ} b
    i7-equation : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) (a b : Nat)
      (sp : S.Spine (S.subTm (S.I7 a b) (S.eps {Γ = Γ})) 1)
      (x : S.Tm Γ) (dx : S.Ap (S.run sp) x)
      (p : S.apTy dx ≡ S.tyOf (S.univ b)) (u v : S.Tm Γ) → S.I7Target a b sp x dx p u v
      → recTm γ w u ≡ recTm γ w v

    ap-universe : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) {f : S.Tm Γ}
      (x : S.Tm Γ) (d : S.Ap f x) (F : M.Tm γ)
      → RankedGraph (S.tyOf f) γ w (M.tyOf {γ} F)
      → (r : Nat) → S.apTy d ≡ (zero , S.U r)
      → M.tyOf {γ} (Ap.apply {γ} F (recTm γ w x)) ≡ (zero , M.universe {γ} r)
    i6-value : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) (a b : Nat) (A : S.Tm Γ)
      (dA : S.Ap (S.subTm (S.I6 a b) S.eps) A)
      (pA : S.tyOf A ≡ (zero , S.U a)) (pI : S.apTy dA ≡ (zero , S.U (suc a)))
      → D.decode {γ} (suc a) (Ap.apply {γ} (i6-head γ a b) (recTm γ w A))
        ≡ M.Pi {γ} (D.decode {γ} a (recTm γ w A)) (M.universe b)
    p-value : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) (a b : Nat) (A B : S.Tm Γ)
      (dA : S.Ap (S.subTm (S.P a b) S.eps) A) (dB : S.Ap (S.runAp dA) B)
      (pA : S.tyOf A ≡ (zero , S.U a))
      (dBx : S.Ap (S.subTm B (S.fstS {A = S.El a A pA} S.id)) (S.sndS S.id))
      (pBx : S.apTy dBx ≡ (zero , S.U b))
      (pP : S.apTy dB ≡ (zero , S.U (max (suc a) b)))
      → D.decode (max (suc a) b) (Ap.apply (Ap.apply (p-head γ a b) (recTm γ w A)) (recTm γ w B))
        ≡ M.Pi (D.decode a (recTm γ w A))
          (D.decode b (Ap.apply
            (M.subTm (recTm γ w B) (Recipes.weak (D.decode a (recTm γ w A))))
            (Opened.fresh (D.decode a (recTm γ w A)))))
    S-native-type : (γ : M.Con) (w : fst (ConGraph S.empty γ)) (a b c : Nat)
      (guards : S.Template.Guards a b c) (D : S.Ty S.empty (Raw.sRank a b c))
      → S.SClassifier a b c guards D → (T : M.Ty γ (Raw.sRank a b c))
      → fst (TyGraph D γ w T) → M.tyOf {γ} (fst (soriginal {γ} a b c)) ≡ (Raw.sRank a b c , T)
    ap-edge : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) {f x : S.Tm Γ}
      (d : S.Ap f x) (F X : M.Tm γ)
      → RankedGraph (S.tyOf f) γ w (M.tyOf {γ} F)
      → RankedGraph (S.tyOf x) γ w (M.tyOf {γ} X)
      → Chain.Chain 1 F (FiniteS.args1 X) (Ap.apply {γ} F X)
    s-value : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) (a b c : Nat)
      (guards : S.Template.Guards a b c)
      (sp : S.Spine (S.subTm (S.S-guarded a b c guards) (S.eps {Γ = Γ})) 3)
      (f g x : S.Tm Γ) (df : S.Ap (S.run sp) f) (dg : S.Ap (S.runAp df) g)
      (dx : S.Ap (S.runAp dg) x) (fx : S.Ap f x) (gx : S.Ap g x)
      (fxgx : S.Ap (S.runAp fx) (S.runAp gx))
      → Witnesses.TermMember ConGraph TyGraph RankedGraph
          (S.subTm (S.S-guarded a b c guards) (S.eps {Γ = Γ})) γ w (s-head γ a b c)
      → Ap.apply {γ} (Ap.apply {γ} (Ap.apply {γ} (Ap.apply {γ} (Ap.apply {γ} (Ap.apply {γ} (s-head γ a b c) (recTm γ w (fst (snd (S.spineData (fst (S.spineData (fst (S.spineData sp))))))))) (recTm γ w (fst (snd (S.spineData (fst (S.spineData sp))))))) (recTm γ w (fst (snd (S.spineData sp))))) (recTm γ w f)) (recTm γ w g)) (recTm γ w x)
        ≡ Ap.apply {γ} (Ap.apply {γ} (recTm γ w f) (recTm γ w x))
            (Ap.apply {γ} (recTm γ w g) (recTm γ w x))
    s-endpoints : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) {head : S.Tm Γ}
      (a b c : Nat) (guards : S.Template.Guards a b c) (sp : S.Spine head 3)
      (f g x : S.Tm Γ) (df : S.Ap (S.run sp) f) (dg : S.Ap (S.runAp df) g)
      (dx : S.Ap (S.runAp dg) x) (fx : S.Ap f x) (gx : S.Ap g x)
      (fxgx : S.Ap (S.runAp fx) (S.runAp gx)) (p : S.apTy dx ≡ S.apTy fxgx)
      (u v : S.Tm Γ) → S.STarget {head = head} a b c guards sp f g x df dg dx fx gx fxgx p u v
      → (H : M.Tm γ) → PathValue (recTm γ w head) H
      → (Witnesses.TermMember ConGraph TyGraph RankedGraph head γ w H
          → recTm γ w (S.runAp dx) ≡ recTm γ w (S.runAp fxgx))
      → recTm γ w u ≡ recTm γ w v
    s-equation : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) (a b c : Nat)
      (guards : S.Template.Guards a b c)
      (sp : S.Spine (S.subTm (S.S-guarded a b c guards) (S.eps {Γ = Γ})) 3)
      (f g x : S.Tm Γ) (df : S.Ap (S.run sp) f) (dg : S.Ap (S.runAp df) g)
      (dx : S.Ap (S.runAp dg) x) (fx : S.Ap f x) (gx : S.Ap g x)
      (fxgx : S.Ap (S.runAp fx) (S.runAp gx)) (p : S.apTy dx ≡ S.apTy fxgx)
      (u v : S.Tm Γ) → S.STarget a b c guards sp f g x df dg dx fx gx fxgx p u v
      → recTm γ w u ≡ recTm γ w v

    p3-value : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) (a b c : Nat) (A : S.Tm Γ)
      (dA : S.Ap (S.subTm (S.P3 a b c) S.eps) A)
      (pA : S.tyOf A ≡ (zero , S.U a)) (pP : S.apTy dA ≡ (zero , S.U (suc (suc a))))
      → D.decode {γ} (suc (suc a)) (Ap.apply {γ} (p3-head γ a b c) (recTm γ w A))
        ≡ M.Pi {γ} (M.Pi {γ} (D.decode {γ} a (recTm γ w A)) (M.universe b)) (M.universe c)

    ExtensionView : ∀ {r} (Γ : S.Con) (A : S.Ty Γ r) → M.Con → Set
    ExtensionView {r} Γ A γ = Σ M.Con λ δ → Σ (fst (ConGraph Γ δ)) λ w →
      Σ (M.Ty δ r) λ T → fst (TyGraph A δ w T) × (M.ext δ T ≡ γ)

    abstract
      term-certificate : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) (t : S.Tm Γ)
        → (Witnesses.TermMember ConGraph TyGraph RankedGraph) t γ w (recTm γ w t)
      term-certificate γ w t = Witnesses.term-member (graph-type γ w t)

      ap-certificate : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) {f : S.Tm Γ}
        (x : S.Tm Γ) (d : S.Ap f x) (F : M.Tm γ)
        → (Witnesses.TermMember ConGraph TyGraph RankedGraph) f γ w F
        → (Witnesses.TermMember ConGraph TyGraph RankedGraph) (S.runAp d) γ w (Ap.apply {γ} F (recTm γ w x))
      ap-certificate γ w x d F mf = Witnesses.term-member (ap-member γ w x d F (Witnesses.TermMember.membership mf))

      ap-chain-certificate : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) {f : S.Tm Γ}
        (x : S.Tm Γ) (d : S.Ap f x) (F : M.Tm γ)
        → (Witnesses.TermMember ConGraph TyGraph RankedGraph) f γ w F
        → (k : Nat) (xs : FS.Fin k → M.Tm γ) (out : M.Tm γ)
        → Chain.Chain k (Ap.apply {γ} F (recTm γ w x)) xs out
        → Chain.Chain (suc k) F (λ i → R.caseFin i (recTm γ w x) xs) out
      ap-chain-certificate γ w x d F mf k xs out rest =
        ap-chain γ w x d F (Witnesses.TermMember.membership mf) k xs out rest

      ap-edge-certificate : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) {f x : S.Tm Γ}
        (d : S.Ap f x) (F X : M.Tm γ)
        → (Witnesses.TermMember ConGraph TyGraph RankedGraph) f γ w F → (Witnesses.TermMember ConGraph TyGraph RankedGraph) x γ w X
        → Chain.Chain 1 F (FiniteS.args1 X) (Ap.apply {γ} F X)
      ap-edge-certificate γ w d F X mf mx =
        ap-edge γ w d F X (Witnesses.TermMember.membership mf) (Witnesses.TermMember.membership mx)

      s-value γ w a b c guards sp f g x df dg dx fx gx fxgx mh =
        let spAB = fst (S.spineData sp)
            spA = fst (S.spineData spAB)
            A = fst (snd (S.spineData spA))
            dA = snd (snd (S.spineData spA))
            B = fst (snd (S.spineData spAB))
            dB = snd (snd (S.spineData spAB))
            C = fst (snd (S.spineData sp))
            dC = snd (snd (S.spineData sp))
            h = s-head γ a b c
            vA = recTm γ w A
            vB = recTm γ w B
            vC = recTm γ w C
            vf = recTm γ w f
            vg = recTm γ w g
            vx = recTm γ w x
            fA = Ap.apply {γ} h vA
            mA = ap-certificate γ w A dA h mh
            fAB = Ap.apply {γ} fA vB
            mAB = ap-certificate γ w B dB fA mA
            fABC = Ap.apply {γ} fAB vC
            mABC = ap-certificate γ w C dC fAB mAB
            fABCf = Ap.apply {γ} fABC vf
            mABCf = ap-certificate γ w f df fABC mABC
            fABCfg = Ap.apply {γ} fABCf vg
            mABCfg = ap-certificate γ w g dg fABCf mABCf
            out = Ap.apply {γ} fABCfg vx
            vfx = Ap.apply {γ} vf vx
            vgx = Ap.apply {γ} vg vx
            right = Ap.apply {γ} vfx vgx
            mf = term-certificate γ w f
            mg = term-certificate γ w g
            mx = term-certificate γ w x
        in FiniteS.S {γ} a b c h vA vB vC vf vg vx out vfx vgx right (s-head-start γ a b c)
          (ap-chain-certificate γ w A dA h mh 5 (λ i → R.caseFin i vB (λ j → R.caseFin j vC (λ k → R.caseFin k vf (FiniteS.args2 vg vx)))) out
            (ap-chain-certificate γ w B dB fA mA 4 (λ i → R.caseFin i vC (λ j → R.caseFin j vf (FiniteS.args2 vg vx))) out
              (ap-chain-certificate γ w C dC fAB mAB 3 (λ i → R.caseFin i vf (FiniteS.args2 vg vx)) out
                (ap-chain-certificate γ w f df fABC mABC 2 (FiniteS.args2 vg vx) out
                  (ap-chain-certificate γ w g dg fABCf mABCf 1 (FiniteS.args1 vx) out
                    (ap-chain-certificate γ w x dx fABCfg mABCfg zero (λ ()) out refl))))))
          (ap-edge-certificate γ w fx vf vx mf mx) (ap-edge-certificate γ w gx vg vx mg mx)
          (ap-edge-certificate γ w fxgx vfx vgx (ap-certificate γ w x fx vf mf) (ap-certificate γ w x gx vg mg))

    ConGraph S.empty' γ = Image.Singleton M.con-isSet M.ε γ
    ConGraph (S.ext' {r = r} Γ A) γ = ExtensionView Γ A γ ,
      Comprehension.Views.view-isProp model {r} (ConGraph Γ) (λ δ w T → TyGraph A δ w T) γ
    ConGraph (S.setCon Γ Δ p q i j) γ = isSetHProp
      (ConGraph Γ γ) (ConGraph Δ γ) (λ k → ConGraph (p k) γ) (λ k → ConGraph (q k) γ) i j

    extend-env : ∀ {r} (Γ : S.Con) (A : S.Ty Γ r) (δ : M.Con)
      (w : fst (ConGraph Γ δ)) (T : M.Ty δ r) → fst (TyGraph A δ w T)
      → fst (ConGraph (S.ext Γ A) (M.ext δ T))
    extend-env Γ A δ w T p = δ , w , T , p , refl

    unextend : ∀ {r} (Γ : S.Con) (A : S.Ty Γ r) (γ : M.Con)
      → fst (ConGraph (S.ext Γ A) γ) → ExtensionView Γ A γ
    unextend Γ A γ w = w

    totalCon S.empty' = M.ε , refl
    totalCon (S.ext' Γ A) =
      let
        δ = fst (totalCon Γ)
        w = snd (totalCon Γ)
        T = fst (totalTy δ w A)
        hT = snd (totalTy δ w A)
      in M.ext δ T , extend-env Γ A δ w T hT
    totalCon (S.setCon Γ Δ p q i j) = isSet→SquareP
      (λ i j → isSetΣ M.con-isSet (λ γ → isProp→isSet
        (snd (isSetHProp (ConGraph Γ γ) (ConGraph Δ γ)
          (λ k → ConGraph (p k) γ) (λ k → ConGraph (q k) γ) i j))))
      (λ k → totalCon (p k)) (λ k → totalCon (q k))
      (λ _ → totalCon Γ) (λ _ → totalCon Δ) i j

    uniqueCon S.empty' γ δ p q = p ∙ sym q
    uniqueCon (S.ext' {r = r} Γ A) γ δ p q =
      let
        γview = unextend Γ A γ p
        δview = unextend Γ A δ q
        γparent = fst γview
        γmember = fst (snd γview)
        γtype = fst (snd (snd γview))
        γtyped = fst (snd (snd (snd γview)))
        γpath = snd (snd (snd (snd γview)))
        δparent = fst δview
        δmember = fst (snd δview)
        δtype = fst (snd (snd δview))
        δtyped = fst (snd (snd (snd δview)))
        δpath = snd (snd (snd (snd δview)))
        assemble = Functional.Assemble.agrees
          (λ (θ : M.Con) (T : M.Ty θ r) → M.ext θ T)
          (ConGraph Γ) (uniqueCon Γ) (totalCon Γ)
          (λ θ v T → fst (TyGraph A θ v T))
          (λ θ v → totalTy θ v A)
          (λ θ v → uniqueTy θ v A)
      in sym γpath ∙ assemble γparent γmember γtype γtyped
        ∙ sym (assemble δparent δmember δtype δtyped) ∙ δpath
    uniqueCon (S.setCon Γ Δ p q i j) = isSet→SquareP
      (λ i j → isProp→isSet (Base.functional-prop M.con-isSet
        (λ γ → isSetHProp (ConGraph Γ γ) (ConGraph Δ γ)
          (λ k → ConGraph (p k) γ) (λ k → ConGraph (q k) γ) i j)))
      (λ k → uniqueCon (p k)) (λ k → uniqueCon (q k))
      (λ _ → uniqueCon Γ) (λ _ → uniqueCon Δ) i j

    env-unique Γ = GraphTotality.unique-total (ConGraph Γ) (uniqueCon Γ)


    recSub γ w S.id' = (γ , w) , M.id {γ}
    recSub γ w S.eps' = (M.ε , refl) , M.eps {γ}
    recSub γ w (S.comp' σ τ) =
      let
        δ = fst (fst (recSub γ w τ))
        v = snd (fst (recSub γ w τ))
        ν = snd (recSub γ w τ)
        θ = fst (fst (recSub δ v σ))
        z = snd (fst (recSub δ v σ))
        μ = snd (recSub δ v σ)
      in
        (θ , z) , M.comp {γ} {δ} {θ} μ ν

    recSub γ w (S.pair' {Δ = Δ} {r = r} {A = A} σ t p) =
      let
        δ = fst (fst (recSub γ w σ))
        v = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
        T = recTy δ v A
      in
        (M.ext δ T , extend-env Δ A δ v T (snd (totalTy δ v A))) ,
              M.pair {γ} {δ} {r} {T} ν (recTm γ w t) (pair-guard γ w A σ t p)

    recSub γ w (S.fstS' {Δ = Δ} {r = r} {A = A} σ) =
      let
        η = fst (fst (recSub γ w σ))
        z = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
        view = unextend Δ A η z
        δ = fst view
        v = fst (snd view)
        T = fst (snd (snd view))
        e = snd (snd (snd (snd view)))
      in
        (δ , v) , M.fstS {γ} {δ} {r} {T}
              (subst (M.Sub γ) (sym e) ν)

    recSub γ w (S.id-left σ i) =
      let
        δ = fst (fst (recSub γ w σ))
        v = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
      in
        (δ , v) , M.id-left {γ} {δ} ν i

    recSub γ w (S.id-right σ i) =
      let
        δ = fst (fst (recSub γ w σ))
        v = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
      in
        (δ , v) , M.id-right {γ} {δ} ν i

    recSub γ w (S.assoc σ τ ν i) =
      let
        δ = fst (fst (recSub γ w ν))
        v = snd (fst (recSub γ w ν))
        ν' = snd (recSub γ w ν)
        θ = fst (fst (recSub δ v τ))
        z = snd (fst (recSub δ v τ))
        τ' = snd (recSub δ v τ)
        ξ = fst (fst (recSub θ z σ))
        u = snd (fst (recSub θ z σ))
        ρ = snd (recSub θ z σ)
      in
        (ξ , u) , M.assoc {γ} {δ} {θ} {ξ} ρ τ' ν' i

    recSub {Δ = Δ} γ w (S.setSub σ τ p q i j) = package-set (ConGraph Δ) γ
      (recSub γ w σ) (recSub γ w τ) (λ k → recSub γ w (p k)) (λ k → recSub γ w (q k)) i j

    recSub γ w (S.eta-empty σ i) =
      let
        δ = fst (fst (recSub γ w σ))
        v = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
      in Comprehension.Empty.terminal-package model γ δ v ν i
    recSub γ w (S.beta-fst' {Δ = Δ} {r = r} {A = A} σ t p i) =
      let
        δ = fst (fst (recSub γ w σ))
        v = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
        T = recTy δ v A
        hA = snd (totalTy δ v A)
        view = unextend Δ A (M.ext δ T) (extend-env Δ A δ v T hA)
      in Comprehension.Views.fst-pair model {r} (ConGraph Δ) (λ η z U → TyGraph A η z U)
        v T hA ν (recTm γ w t) (pair-guard γ w A σ t p) view i

    recSub γ w (S.pair-comp {Θ = Θ} {r = r} {A = A} σ t p τ q i) =
      let
        δ = fst (fst (recSub γ w τ))
        v = snd (fst (recSub γ w τ))
        ν = snd (recSub γ w τ)
        θ = fst (fst (recSub δ v σ))
        z = snd (fst (recSub δ v σ))
        μ = snd (recSub δ v σ)
        T = recTy θ z A
        env = extend-env Θ A θ z T (snd (totalTy θ z A))
        p' = pair-guard δ v A σ t p
        q' = pair-comp-guard γ w A σ t τ q
      in (M.ext θ T , env) , M.pair-comp-with-guard {γ} {δ} {θ} {r} {T}
        μ (recTm δ v t) p' ν q' i

    recSub γ w (S.eta-pair {Δ = Δ} {r = r} {A = A} σ i) =
      let
        η = fst (fst (recSub γ w σ))
        z = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
        view = unextend Δ A η z
        δ = fst view
        v = fst (snd view)
        T = fst (snd (snd view))
        hT = fst (snd (snd (snd view)))
        e = snd (snd (snd (snd view)))
        U = recTy δ v A
        hU = snd (totalTy δ v A)
        k = uniqueTy δ v A T U hT hU
        ν' = subst (M.Sub γ) (sym e) ν
        base = M.fstS {γ} {δ} {r} {T} ν'
        fresh = M.sndS {γ} {δ} {r} {T} ν'
        guard = H.pair-member-guard {γ} {δ} {r} U (TyGraph A δ v) hU (uniqueTy δ v A)
          base fresh (transport refl (transport refl
            (H.action-variable-graph {γ} {δ} {r} T (TyGraph A δ v) hT ν')))
      in Eta.Eta.eta-package model
        (λ ξ → ExtensionView Δ A ξ ,
          Comprehension.Views.view-isProp model {r} (ConGraph Δ) (λ θ u V → TyGraph A θ u V) ξ)
        γ δ η r T U e k z
        (extend-env Δ A δ v U hU) ν guard i

    recTm γ w (S.univ' r) = M.univ {γ} r
    recTm γ w (S.subTm' t σ) =
      let
        δ = fst (fst (recSub γ w σ))
        v = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
      in
        M.subTm {γ} {δ} (recTm δ v t) ν

    recTm γ w (S.sndS' {Δ = Δ} {r = r} {A = A} σ) =
      let
        η = fst (fst (recSub γ w σ))
        z = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
        view = unextend Δ A η z
        δ = fst view
        v = fst (snd view)
        T = fst (snd (snd view))
        e = snd (snd (snd (snd view)))
      in
        M.sndS {γ} {δ} {r} {T}
              (subst (M.Sub γ) (sym e) ν)

    recTm γ w (S.app' A B f x pf px) = Ap.apply {γ} (recTm γ w f) (recTm γ w x)

    recTm γ w (S.tm-id t i) = H.action-tm-id {γ} (recTm γ w t) i
    recTm γ w (S.tm-comp t σ τ i) =
      let
        δ = fst (fst (recSub γ w τ))
        v = snd (fst (recSub γ w τ))
        μ = snd (recSub γ w τ)
        θ = fst (fst (recSub δ v σ))
        z = snd (fst (recSub δ v σ))
        ν = snd (recSub δ v σ)
      in
        H.action-tm-comp {γ} {δ} {θ} (recTm θ z t) ν μ i

    recTm γ w (S.univ-sub r σ i) =
      let
        δ = fst (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
      in
        H.action-univ-sub {γ} {δ} ν r i

    recTm γ w (S.setTm-guarded t u p q e i j) = M.tm-isSet {γ}
      (recTm γ w t) (recTm γ w u) (λ k → recTm γ w (p k)) (λ k → recTm γ w (q k)) i j

    recTm γ w (S.app-sub {Δ = Δ} {Γ = Γ} {f = f} {x = x}
      (S.ap a b A B pf px) σ (S.ap c d D E qf qx) p i) =
      application-substitution γ w A B f x pf px σ D E qf qx i

    recTm γ w (S.beta-snd {Δ = Δ} {r = r} {A = A} σ t p q i) =
      let
        δ = fst (fst (recSub γ w σ))
        v = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
        T = recTy δ v A
        hA = snd (totalTy δ v A)
        view = unextend Δ A (M.ext δ T) (extend-env Δ A δ v T hA)
      in Comprehension.Views.snd-pair model {r} (ConGraph Δ) (λ η z U → TyGraph A η z U)
        v T hA ν (recTm γ w t) (pair-guard γ w A σ t p) view i

    recTm γ w (S.I1-atom a) = At.I1 {γ} a
    recTm γ w (S.I6-atom a b) = At.I6 {γ} a b
    recTm γ w (S.I7-atom a b) = At.I7 {γ} a b
    recTm γ w (S.P3-atom a b c) = At.P3 {γ} a b c
    recTm γ w (S.classifier-atom h g) = Class.classifier {γ} h

    recTm γ w (S.K-typed a b T c) = Const.K {γ} a b
    recTm γ w (S.P-typed a b T c) = Const.P {γ} a b

    recTm γ w (S.code-reflect-guarded r t u pt pu e h i) = code-reflection γ w r t u pt pu e i

    recTm γ w (S.beta-I1-guarded a sp x dx p u v c h i) = i1-equation γ w a sp x dx p u v c i

    recTm γ w (S.beta-K-guarded a b sp x y dx dy p u v c h i) = k-equation γ w a b sp x y dx dy p u v c i

    recTm γ w (S.beta-I7-guarded a b sp x dx p u v c h i) = i7-equation γ w a b sp x dx p u v c i

    recTm γ w (S.exposure-typed s g D cert) = fst (stageOriginal {γ} s)
    recTm γ w (S.S-typed a b c guards D target) = fst (soriginal {γ} a b c)
    recTm γ w (S.beta-S-guarded a b c guards sp f g x df dg dx fx gx fxgx p u v cert h i) = s-equation γ w a b c guards sp f g x df dg dx fx gx fxgx p u v cert i
    recTm γ w (S.image-xi-guarded L R e h i) = image-equation γ w L R e i
    recTm γ w (S.head-rebuild-guarded h g f v fixed rep p i) = rebuild-equation γ w h g f v fixed rep i

    recTm γ w (S.represented-equality-guarded ν A B t u rt ru e h i) =
      represented-equation γ w ν A B t u rt ru e i

    -- Structural tuple projections of an already interpreted substitution.
    project-sub : ∀ {r γ} (Δ : S.Con) (A : S.Ty Δ r)
      → Σ (Σ M.Con (λ δ → fst (ConGraph (S.ext Δ A) δ))) (λ δ → M.Sub γ (fst δ)) → Σ (Σ M.Con (λ δ → fst (ConGraph Δ δ))) (λ δ → M.Sub γ (fst δ))
    project-sub {r} {γ} Δ A ((η , z) , ν) =
      let view = unextend Δ A η z
          δ = fst view
          v = fst (snd view)
          T = fst (snd (snd view))
          e = snd (snd (snd (snd view)))
      in (δ , v) , M.fstS {γ} {δ} {r} {T} (subst (M.Sub γ) (sym e) ν)

    project-term : ∀ {r γ} (Δ : S.Con) (A : S.Ty Δ r)
      → Σ (Σ M.Con (λ δ → fst (ConGraph (S.ext Δ A) δ))) (λ δ → M.Sub γ (fst δ)) → M.Tm γ
    project-term {r} {γ} Δ A ((η , z) , ν) =
      let view = unextend Δ A η z
          δ = fst view
          T = fst (snd (snd view))
          e = snd (snd (snd (snd view)))
      in M.sndS {γ} {δ} {r} {T} (subst (M.Sub γ) (sym e) ν)

    tuple-base : ∀ {Δ γ n} {rs : St.Ranks n} (ts : S.Catalogue.Telescope Δ rs)
      → Σ (Σ M.Con (λ δ → fst (ConGraph (S.Catalogue.end ts) δ))) (λ δ → M.Sub γ (fst δ)) → Σ (Σ M.Con (λ δ → fst (ConGraph Δ δ))) (λ δ → M.Sub γ (fst δ))
    tuple-base S.Catalogue.done z = z
    tuple-base {Δ} {γ} (S.Catalogue.step A ts) z = project-sub {γ = γ} Δ A (tuple-base {S.ext Δ A} {γ} ts z)

    tuple-arguments : ∀ {Δ γ n} {rs : St.Ranks n} (ts : S.Catalogue.Telescope Δ rs)
      → Σ (Σ M.Con (λ δ → fst (ConGraph (S.Catalogue.end ts) δ))) (λ δ → M.Sub γ (fst δ)) → FS.Fin n → M.Tm γ
    tuple-arguments S.Catalogue.done z ()
    tuple-arguments {Δ} {γ} (S.Catalogue.step A ts) z i = St.fin-cases
      (λ _ → M.Tm γ) i (project-term {γ = γ} Δ A (tuple-base {S.ext Δ A} {γ} ts z)) (tuple-arguments {S.ext Δ A} {γ} ts z)

    tuple-run S.Catalogue.done z F = F
    tuple-run {Δ} {γ} (S.Catalogue.step A ts) z F =
      tuple-run {S.ext Δ A} {γ} ts z (Ap.apply {γ} F (project-term {γ = γ} Δ A (tuple-base {S.ext Δ A} {γ} ts z)))

    tuple-base-observe : ∀ {ℓ Γ Δ n} {rs : St.Ranks n} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (ts : S.Catalogue.Telescope Δ rs) (σ : S.Sub Γ (S.Catalogue.end ts))
      (B : Set ℓ)
      (F : (Σ (Σ M.Con (λ δ → fst (ConGraph Δ δ))) (λ δ → M.Sub γ (fst δ))) → B)
      → PathValue (F (recSub γ w (S.Catalogue.base-sub ts σ)))
          (F (tuple-base {Δ} {γ} ts (recSub γ w σ)))
    tuple-base-observe γ w S.Catalogue.done σ B F = path-value (refl {x = F (recSub γ w σ)})
    tuple-base-observe {Δ = Δ} γ w (S.Catalogue.step A ts) σ B F =
      tuple-base-observe γ w ts σ B (λ z → F (project-sub {γ = γ} Δ A z))

    tuple-argument-point : ∀ {Γ Δ n a} {rs : St.Ranks n}
      (γ : M.Con) (w : fst (ConGraph Γ γ)) (A : S.Ty Δ a)
      (ts : S.Catalogue.Telescope (S.ext Δ A) rs) (σ : S.Sub Γ (S.Catalogue.end ts))
      → PathValue (recTm γ w (S.sndS (S.Catalogue.base-sub ts σ)))
        (project-term {γ = γ} Δ A (tuple-base {S.ext Δ A} {γ} ts (recSub γ w σ)))
    tuple-argument-point {Δ = Δ} γ w A ts σ =
      tuple-base-observe γ w ts σ (M.Tm γ) (project-term {γ = γ} Δ A)

    tuple-step-path : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (h x h′ x′ : S.Tm Γ) → S.Catalogue.TermExact h h′ → S.Catalogue.TermExact x x′
      → (F X : M.Tm γ) → PathValue (recTm γ w h) F → PathValue (recTm γ w x) X
      → PathValue (Ap.apply {γ} (recTm γ w h) (recTm γ w x)) (Ap.apply {γ} F X)
    tuple-step-path γ w h x .h .x S.Catalogue.term-exact S.Catalogue.term-exact F X p q =
      path-value (λ i → Ap.apply {γ} (PathValue.at p i) (PathValue.at q i))

    tuple-run-point : ∀ {Γ Δ n} {rs : St.Ranks n}
      (γ : M.Con) (w : fst (ConGraph Γ γ)) (ts : S.Catalogue.Telescope Δ rs)
      (σ : S.Sub Γ (S.Catalogue.end ts)) (h : S.Tm Γ) (ds : S.Catalogue.TupleSpine ts σ h)
      (χ : S.Catalogue.TupleChildren ts σ h ds)
      (F : M.Tm γ) → PathValue (recTm γ w h) F
      → recTm γ w (S.Catalogue.runTuple ts σ h ds) ≡ tuple-run {Δ} {γ} ts (recSub γ w σ) F
    tuple-run-point γ w S.Catalogue.done σ h ds (S.Catalogue.packChildren (S.Catalogue.term-child .h S.Catalogue.term-exact)) F p = PathValue.path p
    tuple-run-point {Δ = Δ} γ w (S.Catalogue.step A ts) σ h (d , ds)
      (S.Catalogue.packChildren (S.Catalogue.term-child h′ ch , S.Catalogue.term-child x′ cx , S.Catalogue.ap-child d′ cd , χ)) F p =
      tuple-run-point γ w ts σ (S.runAp d) ds χ
        (Ap.apply F (project-term {γ = γ} Δ A (tuple-base {S.ext Δ A} {γ} ts (recSub γ w σ))))
        (tuple-step-path γ w h (S.sndS (S.Catalogue.base-sub ts σ)) h′ x′ ch cx F
          (project-term {γ = γ} Δ A (tuple-base {S.ext Δ A} {γ} ts (recSub γ w σ)))
          p (tuple-argument-point γ w A ts σ))

    TyGraph (S.El' r t p) γ w T = Image.Singleton M.ty-isSet (D.decode {γ} r (recTm γ w t)) T
    TyGraph (S.U' r) γ w T = Image.Singleton M.ty-isSet (M.universe {γ} r) T
    TyGraph (S.Pi' {Γ = Γ} A B) γ w T =
      DepImage.Graph.relation (M.Pi {γ}) (TyGraph A γ w)
        (λ V p W → fst (TyGraph B (M.ext γ V) (extend-env Γ A γ w V p) W)) T
    TyGraph (S.subTy' A σ) γ w T =
      let
        δ = fst (fst (recSub γ w σ))
        v = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
      in
        Image.Image (TyGraph A δ v) (λ U → M.subTy {γ} {δ} U ν) T

    TyGraph (S.ty-id' A i) γ w T = H.action-identity-image {γ} (TyGraph A γ w) T i
    TyGraph (S.ty-comp' A σ τ i) γ w T =
      let
        δ = fst (fst (recSub γ w τ))
        v = snd (fst (recSub γ w τ))
        μ = snd (recSub γ w τ)
        θ = fst (fst (recSub δ v σ))
        z = snd (fst (recSub δ v σ))
        ν = snd (recSub δ v σ)
      in
        H.composition-image-path {γ} {δ} {θ}
              (TyGraph A θ z) ν μ T i

    TyGraph (S.U-sub r σ i) γ w T =
      let
        δ = fst (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
      in
        H.action-universe-image {γ} {δ} ν r T i

    TyGraph (S.setTy A B p q i j) γ w T = isSetHProp (TyGraph A γ w T) (TyGraph B γ w T)
      (λ k → TyGraph (p k) γ w T) (λ k → TyGraph (q k) γ w T) i j

    TyGraph (S.El-univ r i) γ w T = Image.Singleton M.ty-isSet (Decoded.decoded-univ {γ} r i) T
    TyGraph (S.El-sub r t p σ q i) γ w T =
      let
        δ = fst (fst (recSub γ w σ))
        v = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
      in
        decode-sub-image {γ} {δ} r (recTm δ v t)
              (graph-guard δ v r t p) ν (reindexed-guard γ w r t σ q) T i

    TyGraph (S.Pi-sub {Δ = Δ} {a = a} {b = b} A B σ i) γ w T =
      let
        δ = fst (fst (recSub γ w σ))
        v = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
      in RelationPath.Package.graph (RelProduct.Path.Fibres.bundle-path model {γ} {δ} {a} {b}
        (TyGraph A δ v) (totalTy δ v A) (uniqueTy δ v A)
        (λ V p W → TyGraph B (M.ext δ V) (extend-env Δ A δ v V p) W)
        (λ V p → totalTy (M.ext δ V) (extend-env Δ A δ v V p) B)
        (λ V p → uniqueTy (M.ext δ V) (extend-env Δ A δ v V p) B)
        ν i) T

    TyGraph (S.beta-I6 a b A dA pA pI i) γ w T =
      FiniteGraphs.Graphs.Simple.Path.image-path model {γ} {a} {zero} (D.decode {γ} a (recTm γ w A)) (λ V → M.universe {M.ext γ V} b)
        (D.decode {γ} (suc a) (Ap.apply {γ} (i6-head γ a b) (recTm γ w A)))
        (i6-value γ w a b A dA pA pI) T i
    TyGraph (S.beta-P a b A B dA dB pA dBx pBx pP i) γ w T =
      FiniteGraphs.Graphs.Simple.Path.image-path model {γ} {a} {b} (D.decode {γ} a (recTm γ w A))
        (λ V → D.decode {M.ext γ V} b (Ap.apply {M.ext γ V}
          (M.subTm {M.ext γ V} {γ} (recTm γ w B) (native-weak V)) (native-fresh V)))
        (D.decode {γ} (max (suc a) b)
          (Ap.apply {γ} (Ap.apply {γ} (p-head γ a b) (recTm γ w A)) (recTm γ w B)))
        (p-value γ w a b A B dA dB pA dBx pBx pP) T i
    TyGraph (S.beta-P3 a b c A dA pA pP i) γ w T =
      FiniteGraphs.Graphs.Double.Path.image-path model {γ} {a} (D.decode {γ} a (recTm γ w A)) b c
        (D.decode {γ} (suc (suc a)) (Ap.apply {γ} (p3-head γ a b c) (recTm γ w A)))
        (p3-value γ w a b c A dA pA pP) T i
    TyGraph (S.decode-exposure-full-traced h g e σ ds t p D cert θ cθ χ i) γ w T =
      SingletonPath.Path.relation M.ty-isSet (TyGraph D γ w) (uniqueTy γ w D) (totalTy γ w D)
      (D.decode {γ} (St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e) (recTm γ w t))
      (full-exposure-value γ w h g e σ ds t p D cert θ cθ χ) T i
    TyGraph (S.decode-exposure-sort-traced h g k e d σ ds t p D cert θ cθ χ i) γ w T =
      SingletonPath.Path.relation M.ty-isSet (TyGraph D γ w) (uniqueTy γ w D) (totalTy γ w D)
      (D.decode {γ} (St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e) (recTm γ w t)) (sort-exposure-value γ w h g k e d σ ds t p D cert θ cθ χ) T i
    TyGraph (S.decode-exposure-domain-traced h g j e σ ds t p D cert θ cθ χ i) γ w T =
      SingletonPath.Path.relation M.ty-isSet (TyGraph D γ w) (uniqueTy γ w D) (totalTy γ w D)
      (D.decode {γ} (St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j) (St.domain-rank (St.domain-ranks h) j) e) (recTm γ w t)) (domain-exposure-value γ w h g j e σ ds t p D cert θ cθ χ) T i
    TyGraph (S.decode-classifier-guarded h g t p D cert i) γ w T =
      SingletonPath.Path.relation M.ty-isSet (TyGraph D γ w) (uniqueTy γ w D) (totalTy γ w D)
      (D.decode {γ} (Basis.rank h) (recTm γ w t)) (classifier-value γ w h g t p D cert) T i

    totalTy γ w (S.El' r t p) = D.decode {γ} r (recTm γ w t) , refl
    totalTy γ w (S.U' r) = M.universe {γ} r , refl
    totalTy γ w (S.Pi' {Γ = Γ} A B) =
      let T = recTy γ w A
          p = snd (totalTy γ w A)
          z = extend-env Γ A γ w T p
          U = recTy (M.ext γ T) z B
          q = snd (totalTy (M.ext γ T) z B)
      in M.Pi T U , ∣ T , p , U , q , refl ∣₁
    totalTy γ w (S.subTy' A σ) =
      let
        δ = fst (fst (recSub γ w σ))
        v = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
      in
        M.subTy {γ} {δ} (recTy δ v A) ν , ∣ recTy δ v A , snd (totalTy δ v A) , refl ∣₁

    totalTy γ w (S.ty-id' A i) =
      let
        value = M.ty-id {γ} (recTy γ w A)
      in
        value i , isProp→PathP
              (λ j → snd (H.action-identity-image {γ} (TyGraph A γ w) (value j) j))
              ∣ recTy γ w A , snd (totalTy γ w A) , refl ∣₁ (snd (totalTy γ w A)) i

    totalTy γ w (S.ty-comp' A σ τ i) =
      let
        δ = fst (fst (recSub γ w τ))
        v = snd (fst (recSub γ w τ))
        μ = snd (recSub γ w τ)
        θ = fst (fst (recSub δ v σ))
        z = snd (fst (recSub δ v σ))
        ν = snd (recSub δ v σ)
      in
        M.ty-comp {γ} {δ} {θ} (recTy θ z A) ν μ i ,
              H.composition-image-witness {γ} {δ} {θ} (TyGraph A θ z) ν μ
                (recTy θ z A) (snd (totalTy θ z A)) i

    totalTy γ w (S.U-sub r σ i) =
      let
        δ = fst (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
        value = M.U-sub {γ} {δ} ν r
      in
        value i , isProp→PathP
              (λ j → snd (H.action-universe-image {γ} {δ} ν r (value j) j))
              ∣ M.universe {δ} r , refl , refl ∣₁ refl i

    totalTy γ w (S.setTy A B p q i j) = isSet→SquareP
      (λ i j → isSetΣ M.ty-isSet (λ T → isProp→isSet
        (snd (isSetHProp (TyGraph A γ w T) (TyGraph B γ w T)
          (λ k → TyGraph (p k) γ w T) (λ k → TyGraph (q k) γ w T) i j))))
      (λ k → totalTy γ w (p k)) (λ k → totalTy γ w (q k))
      (λ _ → totalTy γ w A) (λ _ → totalTy γ w B) i j

    totalTy γ w (S.El-univ r i) = Decoded.decoded-univ {γ} r i , refl
    totalTy γ w (S.El-sub r t p σ q i) =
      let
        δ = fst (fst (recSub γ w σ))
        v = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
      in
        decode-sub-total {γ} {δ} r (recTm δ v t)
              (graph-guard δ v r t p) ν (reindexed-guard γ w r t σ q) i

    totalTy γ w (S.Pi-sub {Δ = Δ} {a = a} {b = b} A B σ i) =
      let
        δ = fst (fst (recSub γ w σ))
        v = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
      in RelationPath.Package.chosen (RelProduct.Path.Fibres.bundle-path model {γ} {δ} {a} {b}
        (TyGraph A δ v) (totalTy δ v A) (uniqueTy δ v A)
        (λ V p W → TyGraph B (M.ext δ V) (extend-env Δ A δ v V p) W)
        (λ V p → totalTy (M.ext δ V) (extend-env Δ A δ v V p) B)
        (λ V p → uniqueTy (M.ext δ V) (extend-env Δ A δ v V p) B)
        ν i)

    totalTy γ w (S.beta-I6 a b A dA pA pI i) =
      FiniteGraphs.Graphs.Simple.Path.total-path model {γ} {a} {zero} (D.decode {γ} a (recTm γ w A)) (λ V → M.universe {M.ext γ V} b)
        (D.decode {γ} (suc a) (Ap.apply {γ} (i6-head γ a b) (recTm γ w A)))
        (i6-value γ w a b A dA pA pI) i
    totalTy γ w (S.beta-P a b A B dA dB pA dBx pBx pP i) =
      FiniteGraphs.Graphs.Simple.Path.total-path model {γ} {a} {b} (D.decode {γ} a (recTm γ w A))
        (λ V → D.decode {M.ext γ V} b (Ap.apply {M.ext γ V}
          (M.subTm {M.ext γ V} {γ} (recTm γ w B) (native-weak V)) (native-fresh V)))
        (D.decode {γ} (max (suc a) b)
          (Ap.apply {γ} (Ap.apply {γ} (p-head γ a b) (recTm γ w A)) (recTm γ w B)))
        (p-value γ w a b A B dA dB pA dBx pBx pP) i
    totalTy γ w (S.beta-P3 a b c A dA pA pP i) =
      FiniteGraphs.Graphs.Double.Path.total-path model {γ} {a} (D.decode {γ} a (recTm γ w A)) b c
        (D.decode {γ} (suc (suc a)) (Ap.apply {γ} (p3-head γ a b c) (recTm γ w A)))
        (p3-value γ w a b c A dA pA pP) i
    totalTy γ w (S.decode-exposure-full-traced h g e σ ds t p D cert θ cθ χ i) =
      SingletonPath.Path.total M.ty-isSet (TyGraph D γ w) (uniqueTy γ w D) (totalTy γ w D)
      (D.decode {γ} (St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e) (recTm γ w t))
      (full-exposure-value γ w h g e σ ds t p D cert θ cθ χ) i
    totalTy γ w (S.decode-exposure-sort-traced h g k e d σ ds t p D cert θ cθ χ i) =
      SingletonPath.Path.total M.ty-isSet (TyGraph D γ w) (uniqueTy γ w D) (totalTy γ w D)
      (D.decode {γ} (St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e) (recTm γ w t)) (sort-exposure-value γ w h g k e d σ ds t p D cert θ cθ χ) i
    totalTy γ w (S.decode-exposure-domain-traced h g j e σ ds t p D cert θ cθ χ i) =
      SingletonPath.Path.total M.ty-isSet (TyGraph D γ w) (uniqueTy γ w D) (totalTy γ w D)
      (D.decode {γ} (St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j) (St.domain-rank (St.domain-ranks h) j) e) (recTm γ w t)) (domain-exposure-value γ w h g j e σ ds t p D cert θ cθ χ) i
    totalTy γ w (S.decode-classifier-guarded h g t p D cert i) =
      SingletonPath.Path.total M.ty-isSet (TyGraph D γ w) (uniqueTy γ w D) (totalTy γ w D)
      (D.decode {γ} (Basis.rank h) (recTm γ w t)) (classifier-value γ w h g t p D cert) i

    uniqueTy γ w (S.El' r t p) T U q q' = q ∙ sym q'
    uniqueTy γ w (S.U' r) T U p q = p ∙ sym q
    uniqueTy γ w (S.Pi' A B) T U p q = pi-canonical γ w A B T p ∙ sym (pi-canonical γ w A B U q)
    uniqueTy γ w (S.subTy' A σ) =
      let
        δ = fst (fst (recSub γ w σ))
        v = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
      in
        Base.image-functional M.ty-isSet (TyGraph A δ v)
              (λ U → M.subTy {γ} {δ} U ν) (uniqueTy δ v A)

    uniqueTy γ w (S.ty-id' A i) = isProp→PathP
      (λ j → Base.functional-prop M.ty-isSet (λ T → H.action-identity-image {γ} (TyGraph A γ w) T j))
      (Base.image-functional M.ty-isSet (TyGraph A γ w) (λ T → M.subTy {γ} {γ} T (M.id {γ}))
        (uniqueTy γ w A)) (uniqueTy γ w A) i
    uniqueTy γ w (S.ty-comp' A σ τ i) =
      let
        δ = fst (fst (recSub γ w τ))
        v = snd (fst (recSub γ w τ))
        μ = snd (recSub γ w τ)
        θ = fst (fst (recSub δ v σ))
        z = snd (fst (recSub δ v σ))
        ν = snd (recSub δ v σ)
      in
        H.composition-image-functional {γ} {δ} {θ}
              (TyGraph A θ z) ν μ (uniqueTy θ z A) i

    uniqueTy γ w (S.U-sub r σ i) =
      let
        δ = fst (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
      in
        isProp→PathP
              (λ j → Base.functional-prop M.ty-isSet (λ T → H.action-universe-image {γ} {δ} ν r T j))
              (Base.image-functional M.ty-isSet (Image.Singleton M.ty-isSet (M.universe {δ} r))
                (λ T → M.subTy {γ} {δ} T ν) (λ T U p q → p ∙ sym q))
              (λ T U p q → p ∙ sym q) i

    uniqueTy γ w (S.setTy A B p q i j) = isSet→SquareP
      (λ i j → isProp→isSet (Base.functional-prop M.ty-isSet
        (λ T → isSetHProp (TyGraph A γ w T) (TyGraph B γ w T)
          (λ k → TyGraph (p k) γ w T) (λ k → TyGraph (q k) γ w T) i j)))
      (λ k → uniqueTy γ w (p k)) (λ k → uniqueTy γ w (q k))
      (λ _ → uniqueTy γ w A) (λ _ → uniqueTy γ w B) i j

    uniqueTy γ w (S.El-univ r i) T U p q = p ∙ sym q
    uniqueTy γ w (S.El-sub r t p σ q i) =
      let
        δ = fst (fst (recSub γ w σ))
        v = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
      in
        decode-sub-unique {γ} {δ} r (recTm δ v t)
              (graph-guard δ v r t p) ν (reindexed-guard γ w r t σ q) i

    uniqueTy γ w (S.Pi-sub {Δ = Δ} {a = a} {b = b} A B σ i) =
      let
        δ = fst (fst (recSub γ w σ))
        v = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
      in RelationPath.Package.unique (RelProduct.Path.Fibres.bundle-path model {γ} {δ} {a} {b}
        (TyGraph A δ v) (totalTy δ v A) (uniqueTy δ v A)
        (λ V p W → TyGraph B (M.ext δ V) (extend-env Δ A δ v V p) W)
        (λ V p → totalTy (M.ext δ V) (extend-env Δ A δ v V p) B)
        (λ V p → uniqueTy (M.ext δ V) (extend-env Δ A δ v V p) B)
        ν i)

    uniqueTy γ w (S.beta-I6 a b A dA pA pI i) =
      FiniteGraphs.Graphs.Simple.Path.functional-path model {γ} {a} {zero} (D.decode {γ} a (recTm γ w A)) (λ V → M.universe {M.ext γ V} b)
        (D.decode {γ} (suc a) (Ap.apply {γ} (i6-head γ a b) (recTm γ w A)))
        (i6-value γ w a b A dA pA pI) i
    uniqueTy γ w (S.beta-P a b A B dA dB pA dBx pBx pP i) =
      FiniteGraphs.Graphs.Simple.Path.functional-path model {γ} {a} {b} (D.decode {γ} a (recTm γ w A))
        (λ V → D.decode {M.ext γ V} b (Ap.apply {M.ext γ V}
          (M.subTm {M.ext γ V} {γ} (recTm γ w B) (native-weak V)) (native-fresh V)))
        (D.decode {γ} (max (suc a) b)
          (Ap.apply {γ} (Ap.apply {γ} (p-head γ a b) (recTm γ w A)) (recTm γ w B)))
        (p-value γ w a b A B dA dB pA dBx pBx pP) i
    uniqueTy γ w (S.beta-P3 a b c A dA pA pP i) =
      FiniteGraphs.Graphs.Double.Path.functional-path model {γ} {a} (D.decode {γ} a (recTm γ w A)) b c
        (D.decode {γ} (suc (suc a)) (Ap.apply {γ} (p3-head γ a b c) (recTm γ w A)))
        (p3-value γ w a b c A dA pA pP) i
    uniqueTy γ w (S.decode-exposure-full-traced h g e σ ds t p D cert θ cθ χ i) T U left right =
      SingletonPath.Path.functional M.ty-isSet (TyGraph D γ w) (uniqueTy γ w D) (totalTy γ w D)
      (D.decode {γ} (St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e) (recTm γ w t))
      (full-exposure-value γ w h g e σ ds t p D cert θ cθ χ) i T U left right
    uniqueTy γ w (S.decode-exposure-sort-traced h g k e d σ ds t p D cert θ cθ χ i) T U left right =
      SingletonPath.Path.functional M.ty-isSet (TyGraph D γ w) (uniqueTy γ w D) (totalTy γ w D)
      (D.decode {γ} (St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e) (recTm γ w t)) (sort-exposure-value γ w h g k e d σ ds t p D cert θ cθ χ) i T U left right
    uniqueTy γ w (S.decode-exposure-domain-traced h g j e σ ds t p D cert θ cθ χ i) T U left right =
      SingletonPath.Path.functional M.ty-isSet (TyGraph D γ w) (uniqueTy γ w D) (totalTy γ w D)
      (D.decode {γ} (St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j) (St.domain-rank (St.domain-ranks h) j) e) (recTm γ w t)) (domain-exposure-value γ w h g j e σ ds t p D cert θ cθ χ) i T U left right
    uniqueTy γ w (S.decode-classifier-guarded h g t p D cert i) T U left right =
      SingletonPath.Path.functional M.ty-isSet (TyGraph D γ w) (uniqueTy γ w D) (totalTy γ w D)
      (D.decode {γ} (Basis.rank h) (recTm γ w t)) (classifier-value γ w h g t p D cert) i T U left right

    project-relation : ∀ {r γ} (Δ : S.Con) (A : S.Ty Δ r)
      → Σ (Σ M.Con (λ δ → fst (ConGraph (S.ext Δ A) δ))) (λ δ → M.Sub γ (fst δ))
      → M.RankedTy γ → Set
    project-relation {r} {γ} Δ A ((η , z) , ν) X =
      let view = unextend Δ A η z
          δ = fst view
          v = fst (snd view)
          T = fst (snd (snd view))
          e = snd (snd (snd (snd view)))
      in RankedFiber {γ} {r} (Image.Image (TyGraph A δ v)
        (λ U → M.subTy {γ} {δ} U (M.fstS {γ} {δ} {r} {T}
          (subst (M.Sub γ) (sym e) ν)))) X

    project-member : ∀ {r γ} (Δ : S.Con) (A : S.Ty Δ r)
      (z : Σ (Σ M.Con (λ δ → fst (ConGraph (S.ext Δ A) δ))) (λ δ → M.Sub γ (fst δ)))
      → project-relation {γ = γ} Δ A z (M.tyOf {γ} (project-term {γ = γ} Δ A z))
    project-member {r} {γ} Δ A ((η , z) , ν) =
      let view = unextend Δ A η z
          δ = fst view
          v = fst (snd view)
          T = fst (snd (snd view))
          q = fst (snd (snd (snd view)))
          e = snd (snd (snd (snd view)))
      in H.action-variable-graph {γ} {δ} {r} T (TyGraph A δ v) q
          (subst (M.Sub γ) (sym e) ν)

    point-graph-type : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (t : S.Tm Γ) (X : M.Tm γ) → PathValue (recTm γ w t) X
      → RankedGraph (S.tyOf t) γ w (M.tyOf {γ} X)
    point-graph-type γ w t X p = transport
      (λ i → Base.RelFiber (classifier-coherence γ w t i) (M.tyOf {γ} X))
      (subst (λ Y → Base.RelFiber (classifier γ w t) (M.tyOf {γ} Y))
        (PathValue.path p) (classifier-member γ w t))

    exact-term-value : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (t u : S.Tm Γ) → S.Catalogue.TermExact t u
      → (X : M.Tm γ) → PathValue (recTm γ w t) X → PathValue (recTm γ w u) X
    exact-term-value γ w t .t S.Catalogue.term-exact X p = p

    exact-term-member : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (t u : S.Tm Γ) → S.Catalogue.TermExact t u
      → (X : M.Tm γ) → RankedGraph (S.tyOf u) γ w (M.tyOf {γ} X)
      → RankedGraph (S.tyOf t) γ w (M.tyOf {γ} X)
    exact-term-member γ w t .t S.Catalogue.term-exact X p = p

    ap-member-at : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) {f : S.Tm Γ}
      (x : S.Tm Γ) (d : S.Ap f x) (F X : M.Tm γ)
      → RankedGraph (S.tyOf f) γ w (M.tyOf {γ} F)
      → RankedGraph (S.tyOf x) γ w (M.tyOf {γ} X)
      → recTm γ w x ≡ X
      → RankedGraph (S.apTy d) γ w (M.tyOf {γ} (Ap.apply {γ} F X))
    ap-member-at {Γ} γ w x d F X mf mx e =
      let
        a = S.Ap.domainRank d
        b = S.Ap.codomainRank d
        A = S.Ap.domain d
        B = S.Ap.codomain d
        T = recTy γ w A
        z = extend-env Γ A γ w T (snd (totalTy γ w A))
        U = recTy (M.ext γ T) z B
        pxX = H.pair-member-guard {γ} {γ} {a} T (TyGraph A γ w) (snd (totalTy γ w A)) (uniqueTy γ w A)
          (M.id {γ}) X
          (transport (λ i → RankedGraph (S.Ap.argumentType d i) γ w (M.tyOf {γ} X)) mx)
        px₀ = cong (M.tyOf {γ}) e ∙ pxX
        native-result : M.Ty γ b → hProp lzero
        native-result = Image.Image (TyGraph B (M.ext γ T) z)
          (λ V → M.subTy {γ} {M.ext γ T} V (M.pair {γ} {γ} {a} {T} (M.id {γ}) (recTm γ w x) px₀))
        result = H.application-member guarded {γ} {a} {b} T U (TyGraph B (M.ext γ T) z)
          (snd (totalTy (M.ext γ T) z B)) F (recTm γ w x)
          (pi-guard γ w A B (M.tyOf {γ} F)
            (transport (λ i → RankedGraph (S.Ap.functionType d i) γ w (M.tyOf {γ} F)) mf)) px₀
      in subst (λ Y → Base.RelFiber (b , native-result) (M.tyOf {γ} (Ap.apply {γ} F Y))) e result

    tuple-step-member : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (h x h′ x′ : S.Tm Γ) → S.Catalogue.TermExact h h′ → S.Catalogue.TermExact x x′
      → (d : S.Ap h x) (F X : M.Tm γ)
      → RankedGraph (S.tyOf h) γ w (M.tyOf {γ} F)
      → RankedGraph (S.tyOf x) γ w (M.tyOf {γ} X)
      → PathValue (recTm γ w x) X
      → RankedGraph (S.apTy d) γ w (M.tyOf {γ} (Ap.apply {γ} F X))
    tuple-step-member γ w h x .h .x S.Catalogue.term-exact S.Catalogue.term-exact d F X mf mx q =
      ap-member-at γ w x d F X mf mx (PathValue.path q)

    ap-edge-child : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ)) {f x : S.Tm Γ}
      (d d′ : S.Ap f x) → S.Catalogue.ApExact d d′
      → (F X : M.Tm γ)
      → RankedGraph (S.tyOf f) γ w (M.tyOf {γ} F)
      → RankedGraph (S.tyOf x) γ w (M.tyOf {γ} X)
      → Chain.Chain 1 F (FiniteS.args1 X) (Ap.apply {γ} F X)
    ap-edge-child γ w d .d S.Catalogue.ap-exact F X mf mx = ap-edge γ w d F X mf mx

    tuple-step-member-child : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (h x h′ x′ : S.Tm Γ) → S.Catalogue.TermExact h h′ → S.Catalogue.TermExact x x′
      → (d d′ : S.Ap h x) → S.Catalogue.ApExact d d′ → (F X : M.Tm γ)
      → RankedGraph (S.tyOf h) γ w (M.tyOf {γ} F)
      → RankedGraph (S.tyOf x) γ w (M.tyOf {γ} X)
      → PathValue (recTm γ w x) X
      → RankedGraph (S.apTy d) γ w (M.tyOf {γ} (Ap.apply {γ} F X))
    tuple-step-member-child γ w h x h′ x′ ch cx d .d S.Catalogue.ap-exact F X mf mx q =
      tuple-step-member γ w h x h′ x′ ch cx d F X mf mx q

    tuple-chain : ∀ {Γ Δ n} {rs : St.Ranks n}
      (γ : M.Con) (w : fst (ConGraph Γ γ)) (ts : S.Catalogue.Telescope Δ rs)
      (σ : S.Sub Γ (S.Catalogue.end ts)) (h : S.Tm Γ) (ds : S.Catalogue.TupleSpine ts σ h)
      (χ : S.Catalogue.TupleChildren ts σ h ds)
      (F : M.Tm γ) → RankedGraph (S.tyOf h) γ w (M.tyOf {γ} F)
      → Chain.Chain n F (tuple-arguments {Δ} {γ} ts (recSub γ w σ)) (tuple-run {Δ} {γ} ts (recSub γ w σ) F)
    tuple-chain γ w S.Catalogue.done σ h ds (S.Catalogue.packChildren (S.Catalogue.term-child .h S.Catalogue.term-exact)) F mf = refl
    tuple-chain {Δ = Δ} {n = suc n} γ w (S.Catalogue.step A ts) σ h (d , ds)
      (S.Catalogue.packChildren (S.Catalogue.term-child h′ ch , S.Catalogue.term-child x′ cx , S.Catalogue.ap-child d′ cd , χ)) F mf =
      fst edge , fst (snd edge) , fst (snd (snd edge)) , fst (snd (snd (snd edge))) ,
      fst (snd (snd (snd (snd edge)))) , fst (snd (snd (snd (snd (snd edge))))) ,
      tuple-chain γ w ts σ (S.runAp d) ds χ (Ap.apply {γ} F X)
        (tuple-step-member-child γ w h (S.sndS (S.Catalogue.base-sub ts σ)) h′ x′ ch cx d d′ cd F X mf mx
          (tuple-argument-point γ w A ts σ))
      where
      X = project-term {γ = γ} Δ A (tuple-base {S.ext Δ A} {γ} ts (recSub γ w σ))
      mx = exact-term-member γ w (S.sndS (S.Catalogue.base-sub ts σ)) x′ cx X
        (point-graph-type γ w x′ X
          (exact-term-value γ w (S.sndS (S.Catalogue.base-sub ts σ)) x′ cx X
            (tuple-argument-point γ w A ts σ)))
      edge = ap-edge-child γ w d d′ cd F X mf mx

    pair-guard {Γ} {Δ} {r} γ w A σ t p =
      let
        δ = fst (fst (recSub γ w σ))
        v = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
      in
        H.pair-member-guard {γ} {δ} {r}
              (recTy δ v A) (TyGraph A δ v) (snd (totalTy δ v A)) (uniqueTy δ v A)
              ν (recTm γ w t)
              (transport (λ i → RankedGraph (p i) γ w (M.tyOf {γ} (recTm γ w t))) (graph-type γ w t))

    argument-guard {r = r} γ w A x px = H.pair-member-guard {γ} {γ} {r}
      (recTy γ w A) (TyGraph A γ w) (snd (totalTy γ w A)) (uniqueTy γ w A)
      (M.id {γ}) (recTm γ w x)
      (transport (λ i → RankedGraph (px i) γ w (M.tyOf {γ} (recTm γ w x))) (graph-type γ w x))

    classifier γ w (S.univ' r) = zero , Image.Singleton M.ty-isSet (M.universe {γ} zero)
    classifier γ w (S.subTm' t σ) =
      let
        δ = fst (fst (recSub γ w σ))
        v = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
      in
        H.action-relation {γ} {δ} (classifier δ v t) ν

    classifier γ w (S.sndS' {Δ = Δ} {r = r} {A = A} σ) =
      let
        η = fst (fst (recSub γ w σ))
        z = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
        view = unextend Δ A η z
        δ = fst view
        v = fst (snd view)
        T = fst (snd (snd view))
        e = snd (snd (snd (snd view)))
      in
        r , Image.Image (TyGraph A δ v)
              (λ U → M.subTy {γ} {δ} U (M.fstS {γ} {δ} {r} {T} (subst (M.Sub γ) (sym e) ν)))

    classifier {Γ} γ w (S.app' {a = a} {b = b} A B f x pf px) =
      let
        T = recTy γ w A
        z = extend-env Γ A γ w T (snd (totalTy γ w A))
      in
        b ,
              Image.Image (TyGraph B (M.ext γ T) z)
                (λ U → M.subTy {γ} {M.ext γ T} U
                  (M.pair {γ} {γ} {a} {T} (M.id {γ}) (recTm γ w x) (argument-guard γ w A x px)))

    classifier γ w (S.tm-id t i) = fst (classifier γ w t) ,
      (λ T → H.action-identity-image {γ} (snd (classifier γ w t)) T i)
    classifier γ w (S.tm-comp t σ τ i) =
      let
        δ = fst (fst (recSub γ w τ))
        v = snd (fst (recSub γ w τ))
        μ = snd (recSub γ w τ)
        θ = fst (fst (recSub δ v σ))
        z = snd (fst (recSub δ v σ))
        ν = snd (recSub δ v σ)
      in
        fst (classifier θ z t) ,
              (λ T → H.composition-image-path {γ} {δ} {θ} (snd (classifier θ z t)) ν μ T i)

    classifier γ w (S.univ-sub r σ i) =
      let
        δ = fst (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
      in
        zero , (λ T → H.action-universe-image {γ} {δ} ν zero T i)

    classifier γ w (S.setTm-guarded t u p q e i j) = Base.relation-set
      (classifier γ w t) (classifier γ w u) (λ k → classifier γ w (p k)) (λ k → classifier γ w (q k)) i j

    classifier γ w (S.app-sub (S.ap a b A B pf px) σ (S.ap c d D E qf qx) p i) =
      source-relation (p i) γ w

    classifier γ w (S.beta-snd σ t p q i) =
      Base.follow (λ j → source-relation (q j) γ w) (classifier-coherence γ w t) i

    classifier γ w (S.I1-atom a) = Basis.rank (Basis.I1 a) , Rel.I1 γ a
    classifier γ w (S.I6-atom a b) = 1 , Rel.I6 γ a
    classifier γ w (S.I7-atom a b) = suc a , Rel.I7 γ a
    classifier γ w (S.P3-atom a b c) = 1 , Rel.P3 γ a
    classifier γ w (S.classifier-atom h g) = zero , Image.Singleton M.ty-isSet (M.universe {γ} (Basis.rank h))

    classifier γ w (S.K-typed a b T c) = Raw.kRank a b , TyGraph T γ w
    classifier γ w (S.P-typed a b T c) = suc (suc a) , TyGraph T γ w

    classifier γ w (S.code-reflect-guarded r t u pt pu e h i) =
      connect (classifier γ w t) (classifier γ w u) (λ j → source-relation (h j) γ w)
        (classifier-coherence γ w t) (classifier-coherence γ w u) i

    classifier γ w (S.beta-I1-guarded a sp x dx p u v c h i) =
      connect (classifier γ w u) (classifier γ w v) (λ j → source-relation (h j) γ w)
        (classifier-coherence γ w u) (classifier-coherence γ w v) i

    classifier γ w (S.beta-K-guarded a b sp x y dx dy p u v c h i) =
      connect (classifier γ w u) (classifier γ w v) (λ j → source-relation (h j) γ w)
        (classifier-coherence γ w u) (classifier-coherence γ w v) i

    classifier γ w (S.beta-I7-guarded a b sp x dx p u v c h i) =
      connect (classifier γ w u) (classifier γ w v) (λ j → source-relation (h j) γ w)
        (classifier-coherence γ w u) (classifier-coherence γ w v) i

    classifier γ w (S.exposure-typed s g D cert) = S.Catalogue.scheme-rank s , TyGraph D γ w
    classifier γ w (S.S-typed a b c guards D target) = Raw.sRank a b c , TyGraph D γ w
    classifier γ w (S.beta-S-guarded a b c guards sp f g x df dg dx fx gx fxgx p u v cert h i) =
      connect (classifier γ w u) (classifier γ w v) (λ j → source-relation (h j) γ w)
        (classifier-coherence γ w u) (classifier-coherence γ w v) i
    classifier γ w (S.image-xi-guarded {f = f} {g = g} L R e h i) =
      connect (classifier γ w f) (classifier γ w g) (λ j → source-relation (h j) γ w)
        (classifier-coherence γ w f) (classifier-coherence γ w g) i
    classifier γ w (S.head-rebuild-guarded h g f v fixed rep p i) =
      connect (classifier γ w f) (classifier γ w v) (λ j → source-relation (p j) γ w)
        (classifier-coherence γ w f) (classifier-coherence γ w v) i

    classifier γ w (S.represented-equality-guarded ν A B t u rt ru e h i) =
      connect (classifier γ w t) (classifier γ w u) (λ j → source-relation (h j) γ w)
        (classifier-coherence γ w t) (classifier-coherence γ w u) i

    classifier-member γ w (S.univ' r) = native-univ-member {γ} r
    classifier-member γ w (S.subTm' t σ) =
      let
        δ = fst (fst (recSub γ w σ))
        v = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
      in
        H.action-member {γ} {δ} (classifier δ v t)
              (recTm δ v t) ν (classifier-member δ v t)

    classifier-member γ w (S.sndS' {Δ = Δ} {r = r} {A = A} σ) =
      let
        η = fst (fst (recSub γ w σ))
        z = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
        view = unextend Δ A η z
        δ = fst view
        v = fst (snd view)
        T = fst (snd (snd view))
        q = fst (snd (snd (snd view)))
        e = snd (snd (snd (snd view)))
      in
        H.action-variable-graph {γ} {δ} {r}
              T (TyGraph A δ v) q (subst (M.Sub γ) (sym e) ν)

    classifier-member {Γ} γ w (S.app' {a = a} {b = b} A B f x pf px) =
      let
        T = recTy γ w A
        z = extend-env Γ A γ w T (snd (totalTy γ w A))
        U = recTy (M.ext γ T) z B
      in
        H.application-member guarded {γ} {a} {b} T U (TyGraph B (M.ext γ T) z)
                (snd (totalTy (M.ext γ T) z B)) (recTm γ w f) (recTm γ w x)
                (pi-guard γ w A B (M.tyOf {γ} (recTm γ w f))
                  (transport (λ i → RankedGraph (pf i) γ w (M.tyOf {γ} (recTm γ w f))) (graph-type γ w f)))
                (argument-guard γ w A x px)

    classifier-member γ w (S.tm-id t i) = isProp→PathP
      (λ j → Base.rel-fibre-prop
        (fst (classifier γ w t) , (λ T → H.action-identity-image {γ} (snd (classifier γ w t)) T j))
        (M.tyOf {γ} (H.action-tm-id {γ} (recTm γ w t) j)))
      (H.action-member {γ} {γ} (classifier γ w t) (recTm γ w t) (M.id {γ}) (classifier-member γ w t))
      (classifier-member γ w t) i
    classifier-member γ w (S.tm-comp t σ τ i) =
      let
        δ = fst (fst (recSub γ w τ))
        v = snd (fst (recSub γ w τ))
        μ = snd (recSub γ w τ)
        θ = fst (fst (recSub δ v σ))
        z = snd (fst (recSub δ v σ))
        ν = snd (recSub δ v σ)
      in
        isProp→PathP
              (λ j → Base.rel-fibre-prop
                (fst (classifier θ z t) , (λ T → H.composition-image-path {γ} {δ} {θ}
                  (snd (classifier θ z t)) ν μ T j))
                (M.tyOf {γ} (H.action-tm-comp {γ} {δ} {θ} (recTm θ z t) ν μ j)))
              (H.action-member {γ} {δ} (H.action-relation {δ} {θ} (classifier θ z t) ν)
                (M.subTm {δ} {θ} (recTm θ z t) ν) μ
                (H.action-member {δ} {θ} (classifier θ z t) (recTm θ z t) ν (classifier-member θ z t)))
              (H.action-member {γ} {θ} (classifier θ z t) (recTm θ z t) (M.comp {γ} {δ} {θ} ν μ)
                (classifier-member θ z t)) i

    classifier-member γ w (S.univ-sub r σ i) =
      let
        δ = fst (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
      in
        H.universe-member-path {γ} {δ} ν r i

    classifier-member γ w (S.setTm-guarded t u p q e i j) = isSet→SquareP
      (λ i j → isProp→isSet (Base.rel-fibre-prop
        (Base.relation-set (classifier γ w t) (classifier γ w u)
          (λ k → classifier γ w (p k)) (λ k → classifier γ w (q k)) i j)
        (M.tyOf {γ} (M.tm-isSet {γ} (recTm γ w t) (recTm γ w u)
          (λ k → recTm γ w (p k)) (λ k → recTm γ w (q k)) i j))))
      (λ k → classifier-member γ w (p k)) (λ k → classifier-member γ w (q k))
      (λ _ → classifier-member γ w t) (λ _ → classifier-member γ w u) i j

    classifier-member γ w (S.app-sub {Δ = Δ} {Γ = Γ} {f = f} {x = x}
      (S.ap a b A B pf px) σ (S.ap c d D E qf qx) p i) =
      let
        δ = fst (fst (recSub γ w σ))
        v = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
        L = recTy δ v A
        l = extend-env Δ A δ v L (snd (totalTy δ v A))
        R = recTy (M.ext δ L) l B
        V = recTy γ w D
        dEnv = extend-env Γ D γ w V (snd (totalTy γ w D))
        W = recTy (M.ext γ V) dEnv E
      in
        isProp→PathP
              (λ j → Base.rel-fibre-prop (source-relation (p j) γ w)
                (M.tyOf {γ} (application-substitution γ w A B f x pf px σ D E qf qx j)))
              (H.action-member {γ} {δ}
                (b , Image.Image (TyGraph B (M.ext δ L) l)
                  (λ T → M.subTy {δ} {M.ext δ L} T
                    (M.pair {δ} {δ} {a} {L} (M.id {δ}) (recTm δ v x) (argument-guard δ v A x px))))
                (Ap.apply {δ} (recTm δ v f) (recTm δ v x)) ν
                (H.application-member guarded {δ} {a} {b} L R (TyGraph B (M.ext δ L) l)
                  (snd (totalTy (M.ext δ L) l B)) (recTm δ v f) (recTm δ v x)
                  (pi-guard δ v A B (M.tyOf {δ} (recTm δ v f))
                    (transport (λ j → RankedGraph (pf j) δ v (M.tyOf {δ} (recTm δ v f))) (graph-type δ v f)))
                  (argument-guard δ v A x px)))
              (H.application-member guarded {γ} {c} {d} V W (TyGraph E (M.ext γ V) dEnv)
                (snd (totalTy (M.ext γ V) dEnv E))
                (M.subTm {γ} {δ} (recTm δ v f) ν) (M.subTm {γ} {δ} (recTm δ v x) ν)
                (pi-guard γ w D E (M.tyOf {γ} (M.subTm {γ} {δ} (recTm δ v f) ν))
                  (transport (λ j → RankedGraph (qf j) γ w (M.tyOf {γ} (M.subTm {γ} {δ} (recTm δ v f) ν)))
                    (reindexed-graph-type γ w f σ)))
                (reindexed-argument-guard γ w D x σ qx)) i


    classifier-member γ w (S.beta-snd {Δ = Δ} {r = r} {A = A} σ t p q i) =
      let
        δ = fst (fst (recSub γ w σ))
        v = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
        T = recTy δ v A
        hA = snd (totalTy δ v A)
        guard = pair-guard γ w A σ t p
        paired = M.pair {γ} {δ} {r} {T} ν (recTm γ w t) guard
        view = unextend Δ A (M.ext δ T) (extend-env Δ A δ v T hA)
        δ' = fst view
        v' = fst (snd view)
        T' = fst (snd (snd view))
        p' = fst (snd (snd (snd view)))
        e' = snd (snd (snd (snd view)))
        value = Comprehension.Views.snd-pair model {r} (ConGraph Δ) (λ η z U → TyGraph A η z U)
          v T hA ν (recTm γ w t) guard view
      in isProp→PathP
        (λ j → Base.rel-fibre-prop
          (Base.follow (λ k → source-relation (q k) γ w) (classifier-coherence γ w t) j)
          (M.tyOf {γ} (value j)))
        (H.action-variable-graph {γ} {δ'} {r} T' (TyGraph A δ' v') p'
          (subst (M.Sub γ) (sym e') paired))
        (classifier-member γ w t) i

    classifier-member γ w (S.I1-atom a) = typed-graph-member {γ} {Basis.rank (Basis.I1 a)}
      (At.I1 {γ} a) (Rel.I1 γ a) (Recipes.I1Type {γ} a) (Rel.I1-member γ a)
      (Change.type-along {Γ = γ} {r = Basis.rank (Basis.I1 a)} {t = At.I1 {γ} a}
        {A = Types.I1Type {γ} a} {B = Recipes.I1Type {γ} a}
        (At.I1-type {γ} a) (Recipes.I1-agrees {γ} a))
    classifier-member γ w (S.I6-atom a b) = typed-graph-member {γ} {1}
      (At.I6 {γ} a b) (Rel.I6 γ a) (Types.I6Type {γ} a) (Rel.I6-member γ a) (At.I6-type {γ} a b)
    classifier-member γ w (S.I7-atom a b) = typed-graph-member {γ} {suc a}
      (At.I7 {γ} a b) (Rel.I7 γ a) (Recipes.I7Type {γ} a) (Rel.I7-member γ a)
      (Change.type-along {Γ = γ} {r = suc a} {t = At.I7 {γ} a b}
        {A = Types.I7Type {γ} a} {B = Recipes.I7Type {γ} a}
        (At.I7-type {γ} a b) (Recipes.I7-agrees {γ} a))
    classifier-member γ w (S.P3-atom a b c) = typed-graph-member {γ} {1}
      (At.P3 {γ} a b c) (Rel.P3 γ a) (Types.P3Type {γ} a) (Rel.P3-member γ a) (At.P3-type {γ} a b c)
    classifier-member γ w (S.classifier-atom h g) = typed-member {γ} {zero}
      (Class.classifier {γ} h) (M.universe {γ} (Basis.rank h)) (Class.classifier-type {γ} h)

    classifier-member γ w (S.K-typed a b T c) = typed-graph-member
      (Const.K {γ} a b) (TyGraph T γ w) (recTy γ w T) (snd (totalTy γ w T))
      (K-native-type γ w a b T c (recTy γ w T) (snd (totalTy γ w T)))
    classifier-member γ w (S.P-typed a b T c) = typed-graph-member
      (Const.P {γ} a b) (TyGraph T γ w) (recTy γ w T) (snd (totalTy γ w T))
      (P-native-type γ w a b T c (recTy γ w T) (snd (totalTy γ w T)))

    classifier-member γ w (S.code-reflect-guarded r t u pt pu e h i) = isProp→PathP
      (λ j → Base.rel-fibre-prop
        (connect (classifier γ w t) (classifier γ w u) (λ k → source-relation (h k) γ w)
          (classifier-coherence γ w t) (classifier-coherence γ w u) j)
        (M.tyOf {γ} (code-reflection γ w r t u pt pu e j)))
      (classifier-member γ w t) (classifier-member γ w u) i
    classifier-member γ w (S.beta-I1-guarded a sp x dx p u v c h i) = isProp→PathP
      (λ j → Base.rel-fibre-prop
        (connect (classifier γ w u) (classifier γ w v) (λ k → source-relation (h k) γ w)
          (classifier-coherence γ w u) (classifier-coherence γ w v) j)
        (M.tyOf {γ} (i1-equation γ w a sp x dx p u v c j)))
      (classifier-member γ w u) (classifier-member γ w v) i

    classifier-member γ w (S.beta-K-guarded a b sp x y dx dy p u v c h i) = isProp→PathP
      (λ j → Base.rel-fibre-prop
        (connect (classifier γ w u) (classifier γ w v) (λ k → source-relation (h k) γ w)
          (classifier-coherence γ w u) (classifier-coherence γ w v) j)
        (M.tyOf {γ} (k-equation γ w a b sp x y dx dy p u v c j)))
      (classifier-member γ w u) (classifier-member γ w v) i

    classifier-member γ w (S.beta-I7-guarded a b sp x dx p u v c h i) = isProp→PathP
      (λ j → Base.rel-fibre-prop
        (connect (classifier γ w u) (classifier γ w v) (λ k → source-relation (h k) γ w)
          (classifier-coherence γ w u) (classifier-coherence γ w v) j)
        (M.tyOf {γ} (i7-equation γ w a b sp x dx p u v c j)))
      (classifier-member γ w u) (classifier-member γ w v) i

    classifier-member γ w (S.exposure-typed s g D cert) = exposure-actual-member γ w s g D cert
    classifier-member γ w (S.S-typed a b c guards D target) = typed-graph-member
      (fst (soriginal {γ} a b c)) (TyGraph D γ w) (recTy γ w D) (snd (totalTy γ w D))
      (S-native-type γ w a b c guards D target (recTy γ w D) (snd (totalTy γ w D)))
    classifier-member γ w (S.beta-S-guarded a b c guards sp f g x df dg dx fx gx fxgx p u v cert h i) = isProp→PathP
      (λ j → Base.rel-fibre-prop
        (connect (classifier γ w u) (classifier γ w v) (λ k → source-relation (h k) γ w)
          (classifier-coherence γ w u) (classifier-coherence γ w v) j)
        (M.tyOf {γ} (s-equation γ w a b c guards sp f g x df dg dx fx gx fxgx p u v cert j)))
      (classifier-member γ w u) (classifier-member γ w v) i
    classifier-member γ w (S.image-xi-guarded {f = f} {g = g} L R e h i) = isProp→PathP
      (λ j → Base.rel-fibre-prop
        (connect (classifier γ w f) (classifier γ w g) (λ k → source-relation (h k) γ w)
          (classifier-coherence γ w f) (classifier-coherence γ w g) j)
        (M.tyOf {γ} (image-equation γ w L R e j)))
      (classifier-member γ w f) (classifier-member γ w g) i
    classifier-member γ w (S.head-rebuild-guarded h g f v fixed rep p i) = isProp→PathP
      (λ j → Base.rel-fibre-prop
        (connect (classifier γ w f) (classifier γ w v) (λ k → source-relation (p k) γ w)
          (classifier-coherence γ w f) (classifier-coherence γ w v) j)
        (M.tyOf {γ} (rebuild-equation γ w h g f v fixed rep j)))
      (classifier-member γ w f) (classifier-member γ w v) i

    classifier-member γ w (S.represented-equality-guarded ν A B t u rt ru e h i) = isProp→PathP
      (λ j → Base.rel-fibre-prop
        (connect (classifier γ w t) (classifier γ w u) (λ k → source-relation (h k) γ w)
          (classifier-coherence γ w t) (classifier-coherence γ w u) j)
        (M.tyOf {γ} (represented-equation γ w ν A B t u rt ru e j)))
      (classifier-member γ w t) (classifier-member γ w u) i

    classifier-coherence γ w (S.univ' r) = refl
    classifier-coherence γ w (S.subTm' t σ) =
      let
        δ = fst (fst (recSub γ w σ))
        v = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
      in
        cong (λ R → H.action-relation {γ} {δ} R ν) (classifier-coherence δ v t)

    classifier-coherence γ w (S.sndS' σ) = refl
    classifier-coherence γ w (S.app' A B f x pf px) = refl

    classifier-coherence γ w (S.tm-id t i) j = fst (classifier-coherence γ w t j) ,
      (λ T → H.action-identity-image {γ} (snd (classifier-coherence γ w t j)) T i)
    classifier-coherence γ w (S.tm-comp t σ τ i) j =
      let
        δ = fst (fst (recSub γ w τ))
        v = snd (fst (recSub γ w τ))
        μ = snd (recSub γ w τ)
        θ = fst (fst (recSub δ v σ))
        z = snd (fst (recSub δ v σ))
        ν = snd (recSub δ v σ)
      in
        fst (classifier-coherence θ z t j) ,
              (λ T → H.composition-image-path {γ} {δ} {θ} (snd (classifier-coherence θ z t j)) ν μ T i)

    classifier-coherence γ w (S.univ-sub r σ i) = refl
    classifier-coherence γ w (S.setTm-guarded t u p q e i j) = isSet→SquareP
      (λ i j → isProp→isSet (Base.relation-set
        (Base.relation-set (classifier γ w t) (classifier γ w u)
          (λ k → classifier γ w (p k)) (λ k → classifier γ w (q k)) i j)
        (source-relation (e i j) γ w)))
      (λ k → classifier-coherence γ w (p k)) (λ k → classifier-coherence γ w (q k))
      (λ _ → classifier-coherence γ w t) (λ _ → classifier-coherence γ w u) i j

    classifier-coherence γ w (S.app-sub (S.ap a b A B pf px) σ (S.ap c d D E qf qx) p i) = refl

    classifier-coherence γ w (S.beta-snd σ t p q i) =
      Base.follow-coherence (λ j → source-relation (q j) γ w) (classifier-coherence γ w t) i

    classifier-coherence γ w (S.I1-atom a) = refl
    classifier-coherence γ w (S.I6-atom a b) = refl
    classifier-coherence γ w (S.I7-atom a b) = refl
    classifier-coherence γ w (S.P3-atom a b c) = refl
    classifier-coherence γ w (S.classifier-atom h g) = refl

    classifier-coherence γ w (S.K-typed a b T c) = refl
    classifier-coherence γ w (S.P-typed a b T c) = refl

    classifier-coherence γ w (S.code-reflect-guarded r t u pt pu e h i) =
      connect-square (classifier γ w t) (classifier γ w u) (λ j → source-relation (h j) γ w)
        (classifier-coherence γ w t) (classifier-coherence γ w u) i

    classifier-coherence γ w (S.beta-I1-guarded a sp x dx p u v c h i) =
      connect-square (classifier γ w u) (classifier γ w v) (λ j → source-relation (h j) γ w)
        (classifier-coherence γ w u) (classifier-coherence γ w v) i

    classifier-coherence γ w (S.beta-K-guarded a b sp x y dx dy p u v c h i) =
      connect-square (classifier γ w u) (classifier γ w v) (λ j → source-relation (h j) γ w)
        (classifier-coherence γ w u) (classifier-coherence γ w v) i

    classifier-coherence γ w (S.beta-I7-guarded a b sp x dx p u v c h i) =
      connect-square (classifier γ w u) (classifier γ w v) (λ j → source-relation (h j) γ w)
        (classifier-coherence γ w u) (classifier-coherence γ w v) i

    classifier-coherence γ w (S.exposure-typed s g D cert) = refl
    classifier-coherence γ w (S.S-typed a b c guards D target) = refl
    classifier-coherence γ w (S.beta-S-guarded a b c guards sp f g x df dg dx fx gx fxgx p u v cert h i) =
      connect-square (classifier γ w u) (classifier γ w v) (λ j → source-relation (h j) γ w)
        (classifier-coherence γ w u) (classifier-coherence γ w v) i
    classifier-coherence γ w (S.image-xi-guarded {f = f} {g = g} L R e h i) =
      connect-square (classifier γ w f) (classifier γ w g) (λ j → source-relation (h j) γ w)
        (classifier-coherence γ w f) (classifier-coherence γ w g) i
    classifier-coherence γ w (S.head-rebuild-guarded h g f v fixed rep p i) =
      connect-square (classifier γ w f) (classifier γ w v) (λ j → source-relation (p j) γ w)
        (classifier-coherence γ w f) (classifier-coherence γ w v) i

    classifier-coherence γ w (S.represented-equality-guarded ν A B t u rt ru e h i) =
      connect-square (classifier γ w t) (classifier γ w u) (λ j → source-relation (h j) γ w)
        (classifier-coherence γ w t) (classifier-coherence γ w u) i

    graph-type γ w t = transport
      (λ i → Base.RelFiber (classifier-coherence γ w t i) (M.tyOf {γ} (recTm γ w t)))
      (classifier-member γ w t)

    native-reindexed-graph-type δ v t {γ} ν =
      transport
        (λ i → Base.RelFiber (H.action-relation {γ} {δ} (classifier-coherence δ v t i) ν)
          (M.tyOf {γ} (M.subTm {γ} {δ} (recTm δ v t) ν)))
        (H.action-member {γ} {δ} (classifier δ v t) (recTm δ v t) ν (classifier-member δ v t))

    reindexed-graph-type γ w t σ =
      native-reindexed-graph-type (fst (fst (recSub γ w σ)))
        (snd (fst (recSub γ w σ))) t (snd (recSub γ w σ))

    pair-comp-guard {r = r} γ w A σ t τ q =
      let
        δ = fst (fst (recSub γ w τ))
        v = snd (fst (recSub γ w τ))
        ν = snd (recSub γ w τ)
        θ = fst (fst (recSub δ v σ))
        z = snd (fst (recSub δ v σ))
        μ = snd (recSub δ v σ)
        T = recTy θ z A
      in H.pair-member-guard {γ} {θ} {r} T (TyGraph A θ z)
        (snd (totalTy θ z A)) (uniqueTy θ z A)
        (M.comp {γ} {δ} {θ} μ ν) (M.subTm {γ} {δ} (recTm δ v t) ν)
        (transport (λ j → RankedGraph (q j) γ w
          (M.tyOf {γ} (M.subTm {γ} {δ} (recTm δ v t) ν)))
          (reindexed-graph-type γ w t τ))

    reindexed-argument-guard {c = c} γ w D x σ qx =
      let
        δ = fst (fst (recSub γ w σ))
        v = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
      in
        H.pair-member-guard {γ} {γ} {c}
              (recTy γ w D) (TyGraph D γ w) (snd (totalTy γ w D)) (uniqueTy γ w D)
              (M.id {γ}) (M.subTm {γ} {δ} (recTm δ v x) ν)
              (transport (λ i → RankedGraph (qx i) γ w (M.tyOf {γ} (M.subTm {γ} {δ} (recTm δ v x) ν)))
                (reindexed-graph-type γ w x σ))

    application-substitution {Γ} {Δ} {a} {b} {c} {d} γ w A B f x pf px σ D E qf qx =
      let
        δ = fst (fst (recSub γ w σ))
        v = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
        L = recTy δ v A
        l = extend-env Δ A δ v L (snd (totalTy δ v A))
        R = recTy (M.ext δ L) l B
        V = recTy γ w D
        dEnv = extend-env Γ D γ w V (snd (totalTy γ w D))
        W = recTy (M.ext γ V) dEnv E
      in
        Natural.app-sub {γ} {δ} {a} {b} {c} {d}
                L R (recTm δ v f) (recTm δ v x)
                (pi-guard δ v A B (M.tyOf {δ} (recTm δ v f))
                  (transport (λ i → RankedGraph (pf i) δ v (M.tyOf {δ} (recTm δ v f))) (graph-type δ v f)))
                (argument-guard δ v A x px) ν V W
                (pi-guard γ w D E (M.tyOf {γ} (M.subTm {γ} {δ} (recTm δ v f) ν))
                  (transport (λ i → RankedGraph (qf i) γ w (M.tyOf {γ} (M.subTm {γ} {δ} (recTm δ v f) ν)))
                    (reindexed-graph-type γ w f σ)))
                (reindexed-argument-guard γ w D x σ qx)

    graph-guard γ w r t p = Base.universe-member-guard {γ} r (M.tyOf {γ} (recTm γ w t))
      (transport (λ i → RankedGraph (p i) γ w (M.tyOf {γ} (recTm γ w t))) (graph-type γ w t))
    reindexed-guard γ w r t σ q =
      let
        δ = fst (fst (recSub γ w σ))
        v = snd (fst (recSub γ w σ))
        ν = snd (recSub γ w σ)
      in
        Base.universe-member-guard {γ} r
              (M.tyOf {γ} (M.subTm {γ} {δ} (recTm δ v t) ν))
              (transport (λ i → RankedGraph (q i) γ w (M.tyOf {γ} (M.subTm {γ} {δ} (recTm δ v t) ν)))
                (reindexed-graph-type γ w t σ))

    abstract
      ap-member {Γ} γ w x d F mf =
        let a = S.Ap.domainRank d
            b = S.Ap.codomainRank d
            A = S.Ap.domain d
            B = S.Ap.codomain d
            T = recTy γ w A
            z = extend-env Γ A γ w T (snd (totalTy γ w A))
            U = recTy (M.ext γ T) z B
        in H.application-member guarded {γ} {a} {b} T U (TyGraph B (M.ext γ T) z)
          (snd (totalTy (M.ext γ T) z B)) F (recTm γ w x)
          (pi-guard γ w A B (M.tyOf {γ} F)
            (transport (λ i → RankedGraph (S.Ap.functionType d i) γ w (M.tyOf {γ} F)) mf))
          (argument-guard γ w A x (S.Ap.argumentType d))

    abstract
      ap-chain {Γ} γ w x d F mf k xs out rest =
        let a = S.Ap.domainRank d
            b = S.Ap.codomainRank d
            A = S.Ap.domain d
            B = S.Ap.codomain d
            T = recTy γ w A
            z = extend-env Γ A γ w T (snd (totalTy γ w A))
            U = recTy (M.ext γ T) z B
        in a , b , T , U ,
          pi-guard γ w A B (M.tyOf {γ} F)
            (transport (λ i → RankedGraph (S.Ap.functionType d i) γ w (M.tyOf {γ} F)) mf) ,
          argument-guard γ w A x (S.Ap.argumentType d) , rest

    abstract
      i1-value γ w a sp x dx =
        let A = fst (snd (S.spineData sp))
            dA = snd (snd (S.spineData sp))
            h = i1-head γ a
            vA = recTm γ w A
            vx = recTm γ w x
            prefix = Ap.apply {γ} h vA
            out = Ap.apply {γ} prefix vx
        in Finite.I1 {γ} a h vA vx out (i1-head-start γ a)
          (ap-chain γ w A dA h (i1-head-member γ a) 1 (λ i → R.caseFin i vx (λ ())) out
            (ap-chain γ w x dx prefix (ap-member γ w A dA h (i1-head-member γ a))
              zero (λ ()) out refl))

    ap-universe γ w x d F mf r p = Base.universe-member-guard {γ} r
      (M.tyOf {γ} (Ap.apply {γ} F (recTm γ w x)))
      (transport (λ i → RankedGraph (p i) γ w (M.tyOf {γ} (Ap.apply {γ} F (recTm γ w x))))
        (ap-member γ w x d F mf))

    abstract
      i6-value γ w a b A dA pA pI =
        let h = i6-head γ a b
            vA = recTm γ w A
            out = Ap.apply {γ} h vA
            mh = i6-head-member γ a b
        in FiniteD.I6 {γ} a b h vA out (graph-guard γ w a A pA)
          (ap-universe γ w A dA h mh (suc a) pI) (i6-head-start γ a b)
          (ap-chain γ w A dA h mh zero (λ ()) out refl)

    abstract
      p-value {Γ} γ w a b A B dA dB pA dBx pBx pP =
        let
          vA = recTm γ w A
          vB = recTm γ w B
          T = D.decode {γ} a vA
          Ω = M.ext γ T
          z = extend-env Γ (S.El a A pA) γ w T refl
          weak = Recipes.weak {γ} {a} T
          F = M.subTm {Ω} {γ} vB weak
          X = Opened.fresh {γ} {a} T
          cod = Ap.apply {Ω} F X
          mf = native-reindexed-graph-type γ w B {Ω} weak
          mx = fresh-member {γ} {a} T
          edge = ap-edge Ω z dBx F X mf mx
          d = S.Ap.domainRank dBx
          e = S.Ap.codomainRank dBx
          V = recTy Ω z (S.Ap.domain dBx)
          zV = extend-env (S.ext Γ (S.El a A pA)) (S.Ap.domain dBx) Ω z V
            (snd (totalTy Ω z (S.Ap.domain dBx)))
          W = recTy (M.ext Ω V) zV (S.Ap.codomain dBx)
          pf = pi-guard Ω z (S.Ap.domain dBx) (S.Ap.codomain dBx) (M.tyOf F)
            (transport (λ i → RankedGraph (S.Ap.functionType dBx i) Ω z (M.tyOf F)) mf)
          px = H.pair-member-guard {Ω} {Ω} {d} V (TyGraph (S.Ap.domain dBx) Ω z)
            (snd (totalTy Ω z (S.Ap.domain dBx))) (uniqueTy Ω z (S.Ap.domain dBx)) (M.id {Ω}) X
            (transport (λ i → RankedGraph (S.Ap.argumentType dBx i) Ω z (M.tyOf X)) mx)
          member = H.application-member guarded {Ω} {d} {e} V W
            (TyGraph (S.Ap.codomain dBx) (M.ext Ω V) zV)
            (snd (totalTy (M.ext Ω V) zV (S.Ap.codomain dBx))) F X pf px
          pCod = Base.universe-member-guard {Ω} b (M.tyOf cod)
            (transport (λ i → RankedGraph (pBx i) Ω z (M.tyOf cod)) member)
          h = p-head γ a b
          mh = p-head-member γ a b
          hA = Ap.apply h vA
          mA = ap-member γ w A dA h mh
          out = Ap.apply hA vB
        in FiniteD.P {γ} a b h vA vB out (graph-guard γ w a A pA)
          (ap-universe γ w B dB hA mA (max (suc a) b) pP) cod pCod (p-head-start γ a b)
          (ap-chain γ w A dA h mh 1 (FiniteD.args1 vB) out
            (ap-chain γ w B dB hA mA zero (λ ()) out refl))
          (Opened.opened T vB cod edge)

    pi-canonical : ∀ {Γ a b} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (A : S.Ty Γ a) (B : S.Ty (S.ext Γ A) b)
      (V : M.Ty γ (max (suc a) b))
      → fst (TyGraph (S.Pi A B) γ w V)
      → V ≡ M.Pi (recTy γ w A)
          (recTy (M.ext γ (recTy γ w A))
            (extended γ w A) B)
    pi-canonical {Γ} {a} {b} γ w A B = DepImage.Graph.Selected.canonical
      (M.Pi {γ} {a} {b}) (TyGraph A γ w)
      (λ V p W → fst (TyGraph B (M.ext γ V) (extend-env Γ A γ w V p) W))
      M.ty-isSet (uniqueTy γ w A) (totalTy γ w A)
      (λ V p → totalTy (M.ext γ V) (extend-env Γ A γ w V p) B)
      (λ V p → uniqueTy (M.ext γ V) (extend-env Γ A γ w V p) B)

    pi-guard : ∀ {Γ a b} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (A : S.Ty Γ a) (B : S.Ty (S.ext Γ A) b) (X : M.RankedTy γ)
      → RankedGraph (max (suc a) b , S.Pi A B) γ w X
      → X ≡ (max (suc a) b , M.Pi (recTy γ w A)
          (recTy (M.ext γ (recTy γ w A))
            (extended γ w A) B))
    pi-guard γ w A B X (e , p) = singleton-member-guard _ X
      (e , pi-canonical γ w A B _ p)

    abstract
      member-equal : ∀ {Γ r} (A : S.Ty Γ r) (γ : M.Con) (w : fst (ConGraph Γ γ))
        (T U : M.Ty γ r) → fst (TyGraph A γ w T) → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) A γ w U → T ≡ U
      member-equal {Γ} {r} A γ w T U p q =
        uniqueTy {Γ} {r} γ w A T U p (Witnesses.TypeMember.membership q)

    abstract
      member-at : ∀ {Γ r} (A : S.Ty Γ r) (γ : M.Con) (w : fst (ConGraph Γ γ))
        (T U : M.Ty γ r) → T ≡ U → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) A γ w U → fst (TyGraph A γ w T)
      member-at {Γ} {r} A γ w T U e q =
        subst (λ V → fst (TyGraph {Γ} {r} A γ w V)) (sym e) (Witnesses.TypeMember.membership q)

    abstract
      member-cast : ∀ {Γ r} (A : S.Ty Γ r) (γ : M.Con) (w : fst (ConGraph Γ γ))
        (T U : M.Ty γ r) → T ≡ U → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) A γ w U → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) A γ w T
      member-cast {Γ} {r} A γ w T U e q = Witnesses.type-member (member-at {Γ} {r} A γ w T U e q)

      reindex-source-pair : ∀ {Γ r} (A : S.Ty S.empty r)
        (γ : M.Con) (w : fst (ConGraph Γ γ)) (w₀ : fst (ConGraph S.empty M.ε)) (T : M.Ty M.ε r)
        (value : Σ (M.Tm M.ε) (λ t → M.tyOf {M.ε} t ≡ (r , T)))
        → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) A M.ε w₀ T
        → RankedGraph (r , S.subTy A (S.eps {Γ = Γ})) γ w
          (M.tyOf {γ} (M.subTm {γ} {M.ε} (fst value) (M.eps {γ})))
      reindex-source-pair {Γ} {r} A γ w w₀ T value q =
        reindex-graph-pair {γ} {r} (TyGraph A M.ε refl) T value
          (subst (λ v → fst (TyGraph A M.ε v T))
            (snd (ConGraph S.empty M.ε) w₀ refl) (Witnesses.TypeMember.membership q))

    extend-member : ∀ {a} (Γ : S.Con) (A : S.Ty Γ a) (γ : M.Con)
      (w : fst (ConGraph Γ γ)) (T : M.Ty γ a) → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) A γ w T
      → fst (ConGraph (S.ext Γ A) (M.ext γ T))
    extend-member Γ A γ w T p = extend-env Γ A γ w T (Witnesses.TypeMember.membership p)

    s-envA : (γ : M.Con) (w : fst (ConGraph S.empty γ)) (a b c : Nat)
      → fst (ConGraph (S.Template.ΓA a b c) (SD.Type.ΓA γ a b c))
    s-envA γ w a b c = extend-env S.empty (S.U a) γ w (M.universe {γ} a) refl

    abstract
      s-bcode-graph : (γ : M.Con) (w : fst (ConGraph S.empty γ)) (a b c : Nat)
        → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) (S.Template.BCode a b c) (SD.Type.ΓA γ a b c)
            (s-envA γ w a b c) (SD.Type.BCode γ a b c)
      s-bcode-graph γ w a b c = Witnesses.type-member
        ∣ SD.Type.A₀ γ a b c , refl , M.universe b , refl , refl ∣₁

    s-envAB : (γ : M.Con) (w : fst (ConGraph S.empty γ)) (a b c : Nat)
      → fst (ConGraph (S.Template.ΓAB a b c) (SD.Type.ΓAB γ a b c))
    s-envAB γ w a b c = extend-member (S.Template.ΓA a b c) (S.Template.BCode a b c)
      (SD.Type.ΓA γ a b c) (s-envA γ w a b c) (SD.Type.BCode γ a b c) (s-bcode-graph γ w a b c)

    abstract
      s-ccode-graph : (γ : M.Con) (w : fst (ConGraph S.empty γ)) (a b c : Nat)
        (pB : S.Template.BGuard a b c)
        → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) (S.Template.One.CCode a b c pB) (SD.Type.ΓAB γ a b c)
            (s-envAB γ w a b c) (SD.Type.CCode γ a b c)
      s-ccode-graph γ w a b c pB = Witnesses.type-member
        ∣ SD.Type.A₁ γ a b c , ∣ SD.Type.A₀ γ a b c , refl , refl ∣₁ ,
          M.Pi (SD.Type.BFamily γ a b c) (M.universe c) ,
          ∣ SD.Type.BFamily γ a b c , refl , M.universe c , refl , refl ∣₁ , refl ∣₁

    s-envABC : (γ : M.Con) (w : fst (ConGraph S.empty γ)) (a b c : Nat)
      (pB : S.Template.BGuard a b c)
      → fst (ConGraph (S.Template.One.ΓABC a b c pB) (SD.Type.ΓABC γ a b c))
    s-envABC γ w a b c pB = extend-member (S.Template.ΓAB a b c) (S.Template.One.CCode a b c pB)
      (SD.Type.ΓAB γ a b c) (s-envAB γ w a b c) (SD.Type.CCode γ a b c) (s-ccode-graph γ w a b c pB)

    abstract
      s-f-graph : (γ : M.Con) (w : fst (ConGraph S.empty γ)) (a b c : Nat)
        (pB : S.Template.BGuard a b c) (pC : S.Template.One.CGuard a b c pB)
        (pCx : S.Template.Two.CxGuard a b c pB pC)
        (pCw : S.Template.Three.CxWeakGuard a b c pB pC pCx)
        → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) (S.Template.Four.F a b c pB pC pCx pCw) (SD.Type.ΓABC γ a b c)
            (s-envABC γ w a b c pB) (SD.Type.F γ a b c)
      s-f-graph γ w a b c pB pC pCx pCw = Witnesses.type-member
        ∣ SD.Type.A₃ γ a b c ,
          ∣ SD.Type.A₁ γ a b c , ∣ SD.Type.A₀ γ a b c , refl , refl ∣₁ , refl ∣₁ ,
          M.Pi (SD.Type.B₃ γ a b c) (D.decode c (SD.Type.Cxy γ a b c)) ,
          ∣ SD.Type.B₃ γ a b c , ∣ SD.Type.BFamily γ a b c , refl , refl ∣₁ ,
            D.decode c (SD.Type.Cxy γ a b c) , refl , refl ∣₁ , refl ∣₁

    s-envABCf : (γ : M.Con) (w : fst (ConGraph S.empty γ)) (a b c : Nat)
      (pB : S.Template.BGuard a b c) (pC : S.Template.One.CGuard a b c pB)
      (pCx : S.Template.Two.CxGuard a b c pB pC)
      (pCw : S.Template.Three.CxWeakGuard a b c pB pC pCx)
      → fst (ConGraph (S.Template.Four.ΓABCf a b c pB pC pCx pCw) (SD.Type.ΓABCf γ a b c))
    s-envABCf γ w a b c pB pC pCx pCw = extend-member (S.Template.One.ΓABC a b c pB)
      (S.Template.Four.F a b c pB pC pCx pCw) (SD.Type.ΓABC γ a b c)
      (s-envABC γ w a b c pB) (SD.Type.F γ a b c) (s-f-graph γ w a b c pB pC pCx pCw)

    abstract
      s-g-graph : (γ : M.Con) (w : fst (ConGraph S.empty γ)) (a b c : Nat)
        (pB : S.Template.BGuard a b c) (pC : S.Template.One.CGuard a b c pB)
        (pCx : S.Template.Two.CxGuard a b c pB pC)
        (pCw : S.Template.Three.CxWeakGuard a b c pB pC pCx)
        → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) (S.Template.Four.G a b c pB pC pCx pCw) (SD.Type.ΓABCf γ a b c)
            (s-envABCf γ w a b c pB pC pCx pCw) (SD.Type.G γ a b c)
      s-g-graph γ w a b c pB pC pCx pCw = Witnesses.type-member
        ∣ SD.Type.A₆ γ a b c ,
          ∣ SD.Type.A₃ γ a b c , ∣ SD.Type.A₁ γ a b c ,
            ∣ SD.Type.A₀ γ a b c , refl , refl ∣₁ , refl ∣₁ , refl ∣₁ ,
          SD.Type.B₆ γ a b c ,
          ∣ SD.Type.B₃ γ a b c , ∣ SD.Type.BFamily γ a b c , refl , refl ∣₁ , refl ∣₁ , refl ∣₁

    s-envABCfg : (γ : M.Con) (w : fst (ConGraph S.empty γ)) (a b c : Nat)
      (pB : S.Template.BGuard a b c) (pC : S.Template.One.CGuard a b c pB)
      (pCx : S.Template.Two.CxGuard a b c pB pC)
      (pCw : S.Template.Three.CxWeakGuard a b c pB pC pCx)
      → fst (ConGraph (S.Template.Four.ΓABCfg a b c pB pC pCx pCw) (SD.Type.ΓABCfg γ a b c))
    s-envABCfg γ w a b c pB pC pCx pCw = extend-member (S.Template.Four.ΓABCf a b c pB pC pCx pCw)
      (S.Template.Four.G a b c pB pC pCx pCw) (SD.Type.ΓABCf γ a b c)
      (s-envABCf γ w a b c pB pC pCx pCw) (SD.Type.G γ a b c) (s-g-graph γ w a b c pB pC pCx pCw)

    abstract
      s-a7-graph : (γ : M.Con) (w : fst (ConGraph S.empty γ)) (a b c : Nat)
        (pB : S.Template.BGuard a b c) (pC : S.Template.One.CGuard a b c pB)
        (pCx : S.Template.Two.CxGuard a b c pB pC)
        (pCw : S.Template.Three.CxWeakGuard a b c pB pC pCx)
        → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) (S.Template.Four.A₇ a b c pB pC pCx pCw) (SD.Type.ΓABCfg γ a b c)
            (s-envABCfg γ w a b c pB pC pCx pCw) (SD.Type.A₇ γ a b c)
      s-a7-graph γ w a b c pB pC pCx pCw = Witnesses.type-member (∣ SD.Type.A₆ γ a b c ,
        ∣ SD.Type.A₃ γ a b c , ∣ SD.Type.A₁ γ a b c ,
          ∣ SD.Type.A₀ γ a b c , refl , refl ∣₁ , refl ∣₁ , refl ∣₁ , refl ∣₁)

    s-envABCfgx : (γ : M.Con) (w : fst (ConGraph S.empty γ)) (a b c : Nat)
      (pB : S.Template.BGuard a b c) (pC : S.Template.One.CGuard a b c pB)
      (pCx : S.Template.Two.CxGuard a b c pB pC)
      (pCw : S.Template.Three.CxWeakGuard a b c pB pC pCx)
      → fst (ConGraph (S.Template.Four.ΓABCfgx a b c pB pC pCx pCw) (SD.Type.ΓABCfgx γ a b c))
    s-envABCfgx γ w a b c pB pC pCx pCw = extend-member (S.Template.Four.ΓABCfg a b c pB pC pCx pCw)
      (S.Template.Four.A₇ a b c pB pC pCx pCw) (SD.Type.ΓABCfg γ a b c)
      (s-envABCfg γ w a b c pB pC pCx pCw) (SD.Type.A₇ γ a b c) (s-a7-graph γ w a b c pB pC pCx pCw)

    abstract
      s-body-graph : (γ : M.Con) (w : fst (ConGraph S.empty γ)) (a b c : Nat)
        (pB : S.Template.BGuard a b c) (pC : S.Template.One.CGuard a b c pB)
        (pCx : S.Template.Two.CxGuard a b c pB pC)
        (pCw : S.Template.Three.CxWeakGuard a b c pB pC pCx)
        (pG : S.Template.Four.GGuard a b c pB pC pCx pCw)
        (pD : S.Template.Four.DiagCGuard a b c pB pC pCx pCw)
        (pDx : S.Template.Five.DiagCxGuard a b c pB pC pCx pCw pG pD)
        → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) (S.Template.Six.body a b c pB pC pCx pCw pG pD pDx) (SD.Type.ΓABCfgx γ a b c)
            (s-envABCfgx γ w a b c pB pC pCx pCw) (SD.Type.body γ a b c)
      s-body-graph γ w a b c pB pC pCx pCw pG pD pDx = Witnesses.type-member (refl {x = SD.Type.body γ a b c})

    member-environment : ∀ {Γ a} (A : S.Ty Γ a) (γ : M.Con)
      (w : fst (ConGraph Γ γ)) (T : M.Ty γ a) → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) A γ w T
      → fst (ConGraph (S.ext Γ A) (M.ext γ T))
    member-environment {Γ} {a} A γ w T p = extend-env {a} Γ A γ w T (Witnesses.TypeMember.membership p)

    TelGraph : ∀ {Γ γ n} {rs : St.Ranks n} (w : fst (ConGraph Γ γ))
      → S.Catalogue.Telescope Γ rs → TargetTel.Tel γ rs → Set
    TelGraph {Γ} {γ} {n} {rs} w = CatalogueGraph.Relations.Related SD.adapted (λ Γ γ → fst (ConGraph Γ γ)) (λ {Γ} {r} A γ w T → Witnesses.TypeMember ConGraph TyGraph RankedGraph {Γ} {r} A γ w T) member-environment {Γ} {γ} w {n} {rs}

    related-end : ∀ {Γ γ n} {rs : St.Ranks n} {w : fst (ConGraph Γ γ)}
      {ts : S.Catalogue.Telescope Γ rs} {us : TargetTel.Tel γ rs}
      → TelGraph w ts us → fst (ConGraph (S.Catalogue.end ts) (TargetTel.end us))
    related-end {w = w} CatalogueGraph.Relations.done = w
    related-end (CatalogueGraph.Relations.step p q) = related-end q

    PrefixCase : (k : Nat) → FS.Fin k → Set
    PrefixCase zero j = Unit
    PrefixCase (suc n) j = ∀ {Γ γ} {rs : St.Ranks n} {w : fst (ConGraph Γ γ)}
      {ts : S.Catalogue.Telescope Γ rs} {us : TargetTel.Tel γ rs}
      → TelGraph w ts us → TelGraph w (S.Catalogue.prefix ts j) (TargetTel.prefix us j)
    prefix-case : ∀ {k} (j : FS.Fin k) → PrefixCase k j
    prefix-case FS.fzero CatalogueGraph.Relations.done = CatalogueGraph.Relations.done
    prefix-case FS.fzero (CatalogueGraph.Relations.step p q) = CatalogueGraph.Relations.done
    prefix-case (FS.fsuc ()) CatalogueGraph.Relations.done
    prefix-case (FS.fsuc j) (CatalogueGraph.Relations.step p q) = CatalogueGraph.Relations.step p (prefix-case j q)

    related-prefix : ∀ {Γ γ n} {rs : St.Ranks n} {w : fst (ConGraph Γ γ)}
      {ts : S.Catalogue.Telescope Γ rs} {us : TargetTel.Tel γ rs}
      → TelGraph w ts us → (j : FS.Fin (suc n))
      → TelGraph w (S.Catalogue.prefix ts j) (TargetTel.prefix us j)
    related-prefix p j = prefix-case j p

    related-domain : ∀ {Γ γ n} {rs : St.Ranks n} {w : fst (ConGraph Γ γ)}
      {ts : S.Catalogue.Telescope Γ rs} {us : TargetTel.Tel γ rs}
      → TelGraph w ts us → (j : FS.Fin n)
      → TelGraph w (S.Catalogue.domain-telescope ts j) (TargetTel.domain us j)
    DomainCase : (k : Nat) → FS.Fin k → Set
    DomainCase zero j = Unit
    DomainCase (suc n) j = ∀ {Γ γ a} {rs : St.Ranks n} {w : fst (ConGraph Γ γ)}
      {A : S.Ty Γ a} {U : M.Ty γ a}
      {ts : S.Catalogue.Telescope (S.ext Γ A) rs} {us : TargetTel.Tel (M.ext γ U) rs}
      (p : Witnesses.TypeMember ConGraph TyGraph RankedGraph A γ w U)
      (q : TelGraph (member-environment A γ w U p) ts us)
      → TelGraph w (S.Catalogue.domain-telescope (S.Catalogue.step A ts) j) (TargetTel.domain (TargetTel.step U us) j)
    domain-case : ∀ {k} (j : FS.Fin k) → DomainCase k j
    domain-case FS.fzero p q = CatalogueGraph.Relations.done
    domain-case (FS.fsuc j) p q = CatalogueGraph.Relations.step p (related-domain q j)
    related-domain CatalogueGraph.Relations.done ()
    related-domain (CatalogueGraph.Relations.step p q) j = domain-case j p q

    related-domain-member : ∀ {Γ γ n} {rs : St.Ranks n} {w : fst (ConGraph Γ γ)}
      {ts : S.Catalogue.Telescope Γ rs} {us : TargetTel.Tel γ rs}
      (p : TelGraph w ts us) (j : FS.Fin n)
      → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) (S.Catalogue.domain-type ts j)
        (TargetTel.end (TargetTel.domain us j)) (related-end (related-domain p j))
        (TargetReadout.domain-type us j)
    DomainMemberCase : (k : Nat) → FS.Fin k → Set
    DomainMemberCase zero j = Unit
    DomainMemberCase (suc n) j = ∀ {Γ γ a} {rs : St.Ranks n} {w : fst (ConGraph Γ γ)}
      {A : S.Ty Γ a} {U : M.Ty γ a}
      {ts : S.Catalogue.Telescope (S.ext Γ A) rs} {us : TargetTel.Tel (M.ext γ U) rs}
      (p : Witnesses.TypeMember ConGraph TyGraph RankedGraph A γ w U)
      (q : TelGraph (member-environment A γ w U p) ts us)
      → Witnesses.TypeMember ConGraph TyGraph RankedGraph
        (S.Catalogue.domain-type (S.Catalogue.step A ts) j)
        (TargetTel.end (TargetTel.domain (TargetTel.step U us) j))
        (related-end (related-domain (CatalogueGraph.Relations.step p q) j))
        (TargetReadout.domain-type (TargetTel.step U us) j)
    domain-member-case : ∀ {k} (j : FS.Fin k) → DomainMemberCase k j
    domain-member-case FS.fzero p q = p
    domain-member-case (FS.fsuc j) p q = related-domain-member q j
    related-domain-member CatalogueGraph.Relations.done ()
    related-domain-member (CatalogueGraph.Relations.step p q) j = domain-member-case j p q

    related-fold : ∀ {Γ γ n r} {rs : St.Ranks n} {w : fst (ConGraph Γ γ)}
      {ts : S.Catalogue.Telescope Γ rs} {us : TargetTel.Tel γ rs}
      (p : TelGraph w ts us) (D : S.Ty (S.Catalogue.end ts) r) (U : M.Ty (TargetTel.end us) r)
      → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) D (TargetTel.end us) (related-end p) U
      → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) (S.Catalogue.fold ts D) γ w (TargetTel.fold us U)
    related-fold CatalogueGraph.Relations.done D U p = p
    related-fold {Γ} {γ} {r = r} {rs = a St.∷ rs} {w}
      (CatalogueGraph.Relations.step {A = A} {U = V} {ts} {us} p q) D U h =
      Witnesses.type-member ∣ V , Witnesses.TypeMember.membership p , TargetTel.fold us U ,
        Witnesses.TypeMember.membership (related-fold q D U h) , refl ∣₁

    related-remaining : ∀ {Γ γ n r} {rs : St.Ranks n} {w : fst (ConGraph Γ γ)}
      {ts : S.Catalogue.Telescope Γ rs} {us : TargetTel.Tel γ rs}
      (p : TelGraph w ts us) (D : S.Ty (S.Catalogue.end ts) r) (U : M.Ty (TargetTel.end us) r)
      → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) D (TargetTel.end us) (related-end p) U
      → (j : FS.Fin (suc n))
      → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) (S.Catalogue.remaining ts D j)
        (TargetTel.end (TargetTel.prefix us j)) (related-end (related-prefix p j))
        (TargetReadout.remaining us U j)
    RemainingCase : (k : Nat) → FS.Fin k → Set
    RemainingCase zero j = Unit
    RemainingCase (suc n) j = ∀ {Γ γ r} {rs : St.Ranks n} {w : fst (ConGraph Γ γ)}
      {ts : S.Catalogue.Telescope Γ rs} {us : TargetTel.Tel γ rs}
      (p : TelGraph w ts us) (D : S.Ty (S.Catalogue.end ts) r) (U : M.Ty (TargetTel.end us) r)
      → Witnesses.TypeMember ConGraph TyGraph RankedGraph D (TargetTel.end us) (related-end p) U
      → Witnesses.TypeMember ConGraph TyGraph RankedGraph (S.Catalogue.remaining ts D j)
        (TargetTel.end (TargetTel.prefix us j)) (related-end (related-prefix p j))
        (TargetReadout.remaining us U j)
    remaining-case : ∀ {k} (j : FS.Fin k) → RemainingCase k j
    remaining-case FS.fzero CatalogueGraph.Relations.done D U h = h
    remaining-case FS.fzero (CatalogueGraph.Relations.step p q) D U h =
      related-fold (CatalogueGraph.Relations.step p q) D U h
    remaining-case (FS.fsuc ()) CatalogueGraph.Relations.done D U h
    remaining-case (FS.fsuc j) (CatalogueGraph.Relations.step p q) D U h = related-remaining q D U h j
    related-remaining p D U h j = remaining-case j p D U h

    tuple-base-related : ∀ {Δ δ γ n} {rs : St.Ranks n} {w : fst (ConGraph Δ δ)}
      {ts : S.Catalogue.Telescope Δ rs} {us : TargetTel.Tel δ rs}
      (p : TelGraph w ts us) (ν : M.Sub γ (TargetTel.end us))
      → tuple-base {Δ} {γ} ts ((TargetTel.end us , related-end p) , ν)
        ≡ ((δ , w) , TargetTuple.base-sub us ν)
    tuple-base-related CatalogueGraph.Relations.done ν = refl
    tuple-base-related {Δ} {δ} {γ} (CatalogueGraph.Relations.step {A = A} p q) ν =
      λ i → project-sub {γ = γ} Δ A (tuple-base-related q ν i)

    tuple-arguments-related : ∀ {Δ δ γ n} {rs : St.Ranks n} {w : fst (ConGraph Δ δ)}
      {ts : S.Catalogue.Telescope Δ rs} {us : TargetTel.Tel δ rs}
      (p : TelGraph w ts us) (ν : M.Sub γ (TargetTel.end us))
      → tuple-arguments {Δ} {γ} ts ((TargetTel.end us , related-end p) , ν)
        ≡ TargetTuple.arguments us ν
    tuple-arguments-related CatalogueGraph.Relations.done ν = funExt (λ ())
    tuple-arguments-related {Δ} {δ} {γ} (CatalogueGraph.Relations.step {A = A} {ts = ts} {us = us} p q) ν =
      funExt (λ i → St.fin-cases
        (λ i → tuple-arguments {Δ} {γ} (S.Catalogue.step A ts)
          ((TargetTel.end us , related-end q) , ν) i
          ≡ TargetTuple.arguments (TargetTel.step _ us) ν i) i
        (λ j → project-term {γ = γ} Δ A (tuple-base-related q ν j))
        (λ j k → tuple-arguments-related q ν k j))

    tuple-chain-aligned : ∀ {Γ Δ δ n} {rs : St.Ranks n} {v : fst (ConGraph Δ δ)}
      (γ : M.Con) (w : fst (ConGraph Γ γ))
      {ts : S.Catalogue.Telescope Δ rs} {us : TargetTel.Tel δ rs}
      (p : TelGraph v ts us) (σ : S.Sub Γ (S.Catalogue.end ts))
      (ν : M.Sub γ (TargetTel.end us))
      → recSub γ w σ ≡ ((TargetTel.end us , related-end p) , ν)
      → (h : S.Tm Γ) (ds : S.Catalogue.TupleSpine ts σ h)
      (χ : S.Catalogue.TupleChildren ts σ h ds) (F : M.Tm γ)
      → RankedGraph (S.tyOf h) γ w (M.tyOf {γ} F)
      → Chain.Chain n F (TargetTuple.arguments us ν) (tuple-run {Δ} {γ} ts (recSub γ w σ) F)
    tuple-chain-aligned {Δ = Δ} γ w {ts} p σ ν point h ds χ F mf =
      subst (λ xs → Chain.Chain _ F xs (tuple-run {Δ} {γ} ts (recSub γ w σ) F))
        (cong (tuple-arguments {Δ} {γ} ts) point ∙ tuple-arguments-related p ν)
        (tuple-chain γ w ts σ h ds χ F mf)

    align-sub : ∀ {Γ Δ} (σ : S.Sub Γ Δ) (γ : M.Con)
      (z : Σ (Σ M.Con (λ δ → fst (ConGraph Δ δ))) (λ δ → M.Sub γ (fst δ)))
      (δ : M.Con) (v : fst (ConGraph Δ δ))
      → isProp (Env Δ)
      → Σ (M.Sub γ δ) (λ ν → z ≡ ((δ , v) , ν))
    align-sub σ γ z δ v uniqueEnv =
      let p = uniqueEnv (fst z) (δ , v)
          q = λ i → fst (p i)
          ν = subst (M.Sub γ) q (snd z)
      in ν , (λ i → p i , toPathP {A = λ j → M.Sub γ (q j)} {x = snd z} {y = ν} refl i)

    fixed-related : (γ : M.Con) (w : fst (ConGraph S.empty γ))
      (h : Basis.Atom) (g : S.ClassifierGuard h)
      → TelGraph w (S.Catalogue.fixed h g)
        (DirectStages.Stages.fixed model decoder application γ h)
    fixed-related γ w (Basis.K a b) g =
      CatalogueGraph.Relations.step (Witnesses.type-member (refl {x = M.universe {γ} a}))
        (CatalogueGraph.Relations.step (Witnesses.type-member (refl {x = M.universe {M.ext γ (M.universe a)} b}))
          (CatalogueGraph.Relations.step (Witnesses.type-member
            ∣ Structure.Structure.varEl SD.adapted {Γ = γ} a ,
              refl {x = Structure.Structure.varEl SD.adapted {Γ = γ} a} , refl {x = K.A₁} ∣₁)
            (CatalogueGraph.Relations.step (Witnesses.type-member
              ∣ Structure.Structure.varEl SD.adapted {Γ = M.ext γ (M.universe a)} b ,
                refl {x = Structure.Structure.varEl SD.adapted {Γ = M.ext γ (M.universe a)} b} , refl {x = K.B₂} ∣₁)
              CatalogueGraph.Relations.done)))
      where module K = KPTypes.Types.KTemplate SD.adapted γ a b
    fixed-related γ w (Basis.P a b) g =
      CatalogueGraph.Relations.step (Witnesses.type-member (refl {x = M.universe {γ} a}))
        (CatalogueGraph.Relations.step (Witnesses.type-member
          ∣ Structure.Structure.varEl SD.adapted {Γ = γ} a , refl , M.universe b , refl , refl ∣₁)
          CatalogueGraph.Relations.done)
    fixed-related γ w (Basis.S a b c) (pB , pC , pCx , pCw , pG , pD , pDx) =
      CatalogueGraph.Relations.step (Witnesses.type-member (refl {x = M.universe {γ} a})) (CatalogueGraph.Relations.step (s-bcode-graph γ w a b c)
        (CatalogueGraph.Relations.step (s-ccode-graph γ w a b c pB)
          (CatalogueGraph.Relations.step (s-f-graph γ w a b c pB pC pCx pCw)
            (CatalogueGraph.Relations.step (s-g-graph γ w a b c pB pC pCx pCw)
              (CatalogueGraph.Relations.step (s-a7-graph γ w a b c pB pC pCx pCw) CatalogueGraph.Relations.done)))))
    fixed-related γ w (Basis.I1 a) g =
      CatalogueGraph.Relations.step (Witnesses.type-member (refl {x = M.universe {γ} a}))
        (CatalogueGraph.Relations.step (Witnesses.type-member
          (refl {x = Structure.Structure.varEl SD.adapted {Γ = γ} a})) CatalogueGraph.Relations.done)
    fixed-related γ w (Basis.I6 a b) g =
      CatalogueGraph.Relations.step (Witnesses.type-member (refl {x = M.universe {γ} a})) CatalogueGraph.Relations.done
    fixed-related γ w (Basis.I7 a b) g =
      CatalogueGraph.Relations.step (Witnesses.type-member (refl {x = M.universe {γ} a}))
        (CatalogueGraph.Relations.step (Witnesses.type-member
          (refl {x = Structure.Structure.varEl SD.adapted {Γ = γ} a})) CatalogueGraph.Relations.done)
    fixed-related γ w (Basis.P3 a b c) g =
      CatalogueGraph.Relations.step (Witnesses.type-member (refl {x = M.universe {γ} a})) CatalogueGraph.Relations.done

    stage-type γ (St.full h e) = DirectStages.Stages.scheme-type model decoder application γ (St.full h e)
    stage-type γ (St.sort-tail h k e d) = DirectStages.Stages.scheme-type model decoder application γ (St.sort-tail h k e d)
    stage-type γ (St.domain-prefix h j e) = DirectStages.Stages.scheme-type model decoder application γ (St.domain-prefix h j e)

    stage-type-ranked : (γ : M.Con) (s : St.Scheme)
      → _≡_ {A = M.RankedTy γ} (S.Catalogue.scheme-rank s , stage-type γ s)
        (St.type-rank s , DirectStages.Stages.scheme-type model decoder application γ s)
    stage-type-ranked γ (St.full h e) = refl
    stage-type-ranked γ (St.sort-tail h k e d) = refl
    stage-type-ranked γ (St.domain-prefix h j e) = refl

    stage-graph : (γ : M.Con) (w : fst (ConGraph S.empty γ))
      (s : St.Scheme) (g : S.Catalogue.Guard s)
      → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) (S.Catalogue.scheme-type s g) γ w
        (stage-type γ s)
    stage-graph γ w (St.full h e) g = related-fold
      (related-prefix (fixed-related γ w h g) e)
      (S.U (St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e))
      (M.universe (St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e)) (Witnesses.type-member refl)
    stage-graph γ w (St.sort-tail h k e d) g = related-fold
      (related-prefix (related-prefix (fixed-related γ w h g) k) e)
      (S.U (St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e))
      (M.universe (St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e)) (Witnesses.type-member refl)
    stage-graph γ w (St.domain-prefix h j e) g = related-fold
      (related-prefix (related-domain (fixed-related γ w h g) j) e)
      (S.U (St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j) (St.domain-rank (St.domain-ranks h) j) e))
      (M.universe (St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j) (St.domain-rank (St.domain-ranks h) j) e)) (Witnesses.type-member refl)

    abstract
      stage-shape : (γ : M.Con) (s : St.Scheme)
        → _≡_ {A = M.RankedTy γ} (S.Catalogue.scheme-rank s , stage-type γ s)
          (St.type-rank s , N.ty (StageAtoms.stageType (N.rawCon γ) s))
      stage-shape γ s = stage-type-ranked γ s ∙ cong (λ T → St.type-rank s , T)
        (DirectStages.Stages.Agreement.scheme-type-agrees model decoder application γ codes s)

      exposure-actual-graph γ w s g D S.exposure-classifier = stage-graph γ w s g

      exposure-actual-member γ w s g D cert = typed-graph-member {γ} {S.Catalogue.scheme-rank s}
        (fst (stageOriginal {γ} s)) (TyGraph D γ w)
        (stage-type γ s) (Witnesses.TypeMember.membership (exposure-actual-graph γ w s g D cert))
        (snd (stageOriginal {γ} s) ∙ sym (stage-shape γ s))

      exposure-member γ w s g = typed-graph-member {γ} {S.Catalogue.scheme-rank s}
        (fst (stageOriginal {γ} s)) (TyGraph (S.Catalogue.scheme-type s g) γ w)
        (stage-type γ s) (Witnesses.TypeMember.membership (stage-graph γ w s g))
        (snd (stageOriginal {γ} s) ∙ sym (stage-shape γ s))

    fixed-tail-member : (γ : M.Con) (w : fst (ConGraph S.empty γ))
      (h : Basis.Atom) (g : S.ClassifierGuard h)
      → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) (S.Catalogue.tail h g)
        (StageTel.Telescope.end SD.adapted (DirectStages.Stages.fixed model decoder application γ h))
        (related-end (fixed-related γ w h g))
        (DirectStages.Stages.tail model decoder application γ h)
    fixed-tail-member γ w (Basis.K a b) g = Witnesses.type-member (NativeKTail.proof γ a b)
    fixed-tail-member γ w (Basis.P a b) g = Witnesses.type-member (refl {x = DirectStages.Stages.tail model decoder application γ (Basis.P a b)})
    fixed-tail-member γ w (Basis.S a b c) (pB , pC , pCx , pCw , pG , pD , pDx) =
      s-body-graph γ w a b c pB pC pCx pCw pG pD pDx
    fixed-tail-member γ w (Basis.I1 a) g = Witnesses.type-member (NativeI1Tail.proof γ a)
    fixed-tail-member γ w (Basis.I6 a b) g = Witnesses.type-member (refl {x = DirectStages.Stages.tail model decoder application γ (Basis.I6 a b)})
    fixed-tail-member γ w (Basis.I7 a b) g = Witnesses.type-member (refl {x = DirectStages.Stages.tail model decoder application γ (Basis.I7 a b)})
    fixed-tail-member γ w (Basis.P3 a b c) g = Witnesses.type-member (refl {x = DirectStages.Stages.tail model decoder application γ (Basis.P3 a b c)})

    full-remaining-member : (γ : M.Con) (w : fst (ConGraph S.empty γ))
      (h : Basis.Atom) (g : S.ClassifierGuard h) (e : FS.Fin (suc (St.arity h)))
      → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) (S.Catalogue.remaining (S.Catalogue.fixed h g) (S.Catalogue.tail h g) e)
        (StageTel.Telescope.end SD.adapted (StageTel.Telescope.prefix SD.adapted
          (DirectStages.Stages.fixed model decoder application γ h) e))
        (related-end (related-prefix (fixed-related γ w h g) e))
        (DirectStages.Stages.remaining model decoder application γ
          (DirectStages.Stages.fixed model decoder application γ h)
          (DirectStages.Stages.tail model decoder application γ h) e)
    full-remaining-member γ w h g e = related-remaining (fixed-related γ w h g)
      (S.Catalogue.tail h g) (DirectStages.Stages.tail model decoder application γ h)
      (fixed-tail-member γ w h g) e

    abstract
      member-context : ∀ {Δ r} (A : S.Ty Δ r) (θ : M.Con)
        (wθ : fst (ConGraph Δ θ)) (δ : M.Con) (e : θ ≡ δ)
        (wδ : fst (ConGraph Δ δ)) (T : M.Ty θ r)
        → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) A θ wθ T
        → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) A δ wδ (subst (λ ξ → M.Ty ξ r) e T)
      member-context {Δ} {r} A θ wθ δ e wδ T p = J
        (λ δ e → (wδ : fst (ConGraph Δ δ))
          → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) A δ wδ (subst (λ ξ → M.Ty ξ r) e T))
        (λ wδ → subst (λ w → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) A θ w (subst (λ ξ → M.Ty ξ r) refl T))
          (snd (ConGraph Δ θ) wθ wδ)
          (subst ((Witnesses.TypeMember ConGraph TyGraph RankedGraph) A θ wθ) (sym (substRefl {B = λ ξ → M.Ty ξ r} T)) p)) e wδ

      subTy-context : ∀ {γ θ δ r} (e : θ ≡ δ) (T : M.Ty θ r) (ν : M.Sub γ δ)
        → M.subTy T (subst (M.Sub γ) (sym e) ν)
          ≡ M.subTy (subst (λ ξ → M.Ty ξ r) e T) ν
      subTy-context {γ} {θ} {r = r} e T = J
        (λ δ e → (ν : M.Sub γ δ)
          → M.subTy T (subst (M.Sub γ) (sym e) ν)
            ≡ M.subTy (subst (λ ξ → M.Ty ξ r) e T) ν)
        (λ ν → cong (M.subTy T) (substRefl {B = M.Sub γ} ν)
          ∙ cong (λ U → M.subTy U ν) (sym (substRefl {B = λ ξ → M.Ty ξ r} T))) e

      substituted-member : ∀ {Γ Δ r} (γ : M.Con) (w : fst (ConGraph Γ γ))
        (A : S.Ty Δ r) (σ : S.Sub Γ Δ) (θ : M.Con) (wθ : fst (ConGraph Δ θ))
        (e : θ ≡ fst (fst (recSub γ w σ))) (T : M.Ty θ r)
        → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) A θ wθ T
        → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) (S.subTy A σ) γ w
          (M.subTy T (subst (M.Sub γ) (sym e) (snd (recSub γ w σ))))
      substituted-member {Γ} {Δ} {r} γ w A σ θ wθ e T p = Witnesses.type-member
        ∣ subst (λ ξ → M.Ty ξ r) e T ,
          Witnesses.TypeMember.membership (member-context {Δ} {r} A θ wθ
            (fst (fst (recSub γ w σ))) e (snd (fst (recSub γ w σ))) T p) ,
          subTy-context {γ} {θ} {fst (fst (recSub γ w σ))} {r} e T (snd (recSub γ w σ)) ∣₁

    stage-head γ s = M.subTm {γ} {M.ε} (fst (stageOriginal {M.ε} s)) (M.eps {γ})

    abstract
      stage-head-start : ∀ {m} (γ : M.Con) (s : St.Scheme)
        (ρ : FS.Fin m → R.Raw Nat (NativeContext.length (N.rawCon γ)))
        → ∥ NativeTyping.Beta (R.replace ρ (StageRaw.subject s)) (body (stage-head γ s)) ∥₁
      stage-head-start γ s ρ =
        let environment = NativeSubstitution.sub-images (N.rawSub (M.eps {γ}))
        in PT.map
        (NativeTyping.beta-trans (NativeInversion.beta-path
          (sym (StageRaw.subject-replace ρ s)
            ∙ StageRaw.subject-replace environment s
            ∙ cong (R.replace environment) (sym (stage-code {M.ε} s)))))
        (Reindexing.Reindexing.term-sound action {γ} {M.ε}
          (fst (stageOriginal {M.ε} s)) (M.eps {γ}))

      stage-head-at : ∀ {Γ} (γ : M.Con) (w : fst (ConGraph Γ γ))
        (s : St.Scheme) (g : S.Catalogue.Guard s) (u : S.Tm Γ)
        → S.Catalogue.TermExact (S.subTm (S.exposure s g) S.eps) u
        → RankedGraph (S.tyOf u) γ w (M.tyOf {γ} (recTm γ w u))
        → RankedGraph (S.tyOf (S.subTm (S.exposure s g) (S.eps {Γ = Γ}))) γ w
            (M.tyOf {γ} (stage-head γ s))
      stage-head-at γ w s g ._ S.Catalogue.term-exact p = p

      stage-tuple-head-member : ∀ {Γ Δ n} {rs : St.Ranks n}
        (γ : M.Con) (w : fst (ConGraph Γ γ))
        (s : St.Scheme) (g : S.Catalogue.Guard s)
        (ts : S.Catalogue.Telescope Δ rs) (σ : S.Sub Γ (S.Catalogue.end ts))
        (ds : S.Catalogue.TupleSpine ts σ (S.subTm (S.exposure s g) S.eps))
        → S.Catalogue.TupleChildren ts σ (S.subTm (S.exposure s g) S.eps) ds
        → RankedGraph (S.tyOf (S.subTm (S.exposure s g) (S.eps {Γ = Γ}))) γ w
            (M.tyOf {γ} (stage-head γ s))
      stage-tuple-head-member γ w s g S.Catalogue.done σ ds
        (S.Catalogue.packChildren (S.Catalogue.term-child u cert)) =
        stage-head-at γ w s g u cert (graph-type γ w u)
      stage-tuple-head-member γ w s g (S.Catalogue.step A ts) σ (d , ds)
        (S.Catalogue.packChildren (S.Catalogue.term-child u cert , cx , ac , χ)) =
        stage-head-at γ w s g u cert (graph-type γ w u)

      exact-type-member : ∀ {Γ r} (A B : S.Ty Γ r) → S.TypeExact A B
        → (γ : M.Con) (w : fst (ConGraph Γ γ)) (T : M.Ty γ r)
        → Witnesses.TypeMember ConGraph TyGraph RankedGraph A γ w T
        → Witnesses.TypeMember ConGraph TyGraph RankedGraph B γ w T
      exact-type-member A .A S.type-exact γ w T p = p

      substituted-member-point : ∀ {Γ Δ r} (γ : M.Con) (w : fst (ConGraph Γ γ))
        (A : S.Ty Δ r) (σ : S.Sub Γ Δ) (δ : M.Con) (v : fst (ConGraph Δ δ))
        (ν : M.Sub γ δ) → recSub γ w σ ≡ ((δ , v) , ν)
        → (T : M.Ty δ r) → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) A δ v T
        → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) (S.subTy A σ) γ w (M.subTy T ν)
      substituted-member-point {r = r} γ w A σ δ v ν point T p = Witnesses.type-member
        (transport (λ i → fst (Image.Image
          (TyGraph A (fst (fst (point (~ i)))) (snd (fst (point (~ i)))))
          (λ U → M.subTy {γ} U (snd (point (~ i)))) (M.subTy T ν)))
          ∣ T , Witnesses.TypeMember.membership p , refl ∣₁)

    abstract
      full-exposure-point γ w h g e σ ds t p A (S.full-target-with sR cR) χ =
        tuple-run-point γ w (S.Catalogue.prefix (S.Catalogue.fixed h g) e) σ
          (S.subTm (S.exposure (St.full h e) g) S.eps) ds χ
          (stage-head γ (St.full h e)) (path-value (refl {x = stage-head γ (St.full h e)}))

      full-exposure-value γ w h g e σ ds t p A cert θ cθ χ =
        full-exposure-at γ w h g e σ ds t p A cert θ cθ χ (env-unique θ) (recTm γ w t)
          (full-exposure-point γ w h g e σ ds t p A cert χ)
          (graph-guard γ w (St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e) t p)
          (recTy γ w A) (snd (totalTy γ w A)) (uniqueTy γ w A)

      full-exposure-at {Γ} γ w h g e σ ds t p A (S.full-target-with sR cR) θ S.full-context χ uniqueEnv V eV native-valid T pT uT =
        let
            rank = St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e
            fixed = DirectStages.Stages.fixed model decoder application M.ε h
            tail = DirectStages.Stages.tail model decoder application M.ε h
            prefix = TargetTel.prefix fixed e
            source = S.Catalogue.prefix (S.Catalogue.fixed h g) e
            related = related-prefix (fixed-related M.ε refl h g) e
            target-context = TargetTel.end prefix
            target-env = related-end related
            aligned = align-sub σ γ (recSub γ w σ) target-context target-env uniqueEnv
            ν = fst aligned
            agreement = snd aligned
            head = stage-head γ (St.full h e)
            out = tuple-run source (recSub γ w σ) head
            output-path = eV
            valid = sym (cong (M.tyOf {γ}) output-path) ∙ native-valid
            environment = NativeSubstitution.sub-images (N.rawSub (TargetTuple.base-sub prefix ν))
            chain = tuple-chain-aligned γ w related σ ν agreement
              (S.subTm (S.exposure (St.full h e) g) S.eps) ds χ head
              (stage-tuple-head-member γ w (St.full h e) g source σ ds χ)
            literal = DirectStages.Stages.Agreement.fixed-full model decoder application M.ε codes h
            remaining = DirectStages.Stages.remaining model decoder application M.ε fixed tail e
            residual-member = exact-type-member
              (S.Catalogue.remaining (S.Catalogue.fixed h g) (S.Catalogue.tail h g) e) sR cR
              target-context target-env remaining (full-remaining-member M.ε refl h g e)
            member = substituted-member-point γ w sR σ
              target-context target-env ν agreement remaining residual-member
        in
          cong (D.decode {γ} rank) output-path
          ∙ Eval.exposed fixed tail (StageRaw.fixed h) literal e ν head out valid
              (stage-head-start γ (St.full h e) environment)
              (AdaptedChains.Adapt.chain model decoder application (St.index e) head
                (TargetTuple.arguments prefix ν) out chain)
          ∙ uT (M.subTy remaining ν) T
              (Witnesses.TypeMember.membership member) pT

    abstract
      sort-exposure-point γ w h g k e d σ ds t p A (S.sort-target-with sR cR) χ =
        tuple-run-point γ w (S.Catalogue.prefix (S.Catalogue.prefix (S.Catalogue.fixed h g) k) e) σ
          (S.subTm (S.exposure (St.sort-tail h k e d) g) S.eps) ds χ
          (stage-head γ (St.sort-tail h k e d)) (path-value (refl {x = stage-head γ (St.sort-tail h k e d)}))

      sort-exposure-value γ w h g k e d σ ds t p A cert θ cθ χ =
        sort-exposure-at γ w h g k e d σ ds t p A cert θ cθ χ (env-unique θ) (recTm γ w t)
          (sort-exposure-point γ w h g k e d σ ds t p A cert χ)
          (graph-guard γ w (St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e) t p)
          (recTy γ w A) (snd (totalTy γ w A)) (uniqueTy γ w A)

      sort-exposure-at {Γ} γ w h g k e d σ ds t p A (S.sort-target-with sR cR) θ S.sort-context χ uniqueEnv V eV native-valid T pT uT =
        let
          rank = St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e
          fixed = TargetTel.prefix (DirectStages.Stages.fixed model decoder application M.ε h) k
          tail = M.universe d
          prefix = TargetTel.prefix fixed e
          source = S.Catalogue.prefix (S.Catalogue.prefix (S.Catalogue.fixed h g) k) e
          prefix-related = related-prefix (fixed-related M.ε refl h g) k
          related = related-prefix prefix-related e
          target-context = TargetTel.end prefix
          target-env = related-end related
          aligned = align-sub σ γ (recSub γ w σ) target-context target-env uniqueEnv
          ν = fst aligned
          agreement = snd aligned
          head = stage-head γ (St.sort-tail h k e d)
          out = tuple-run source (recSub γ w σ) head
          output-path = eV
          valid = sym (cong (M.tyOf {γ}) output-path) ∙ native-valid
          environment = NativeSubstitution.sub-images (N.rawSub (TargetTuple.base-sub prefix ν))
          chain = tuple-chain-aligned γ w related σ ν agreement
            (S.subTm (S.exposure (St.sort-tail h k e d) g) S.eps) ds χ head
            (stage-tuple-head-member γ w (St.sort-tail h k e d) g source σ ds χ)
          literal = DirectStages.Stages.Agreement.prefix-full model decoder application M.ε codes h k d
          remaining = DirectStages.Stages.remaining model decoder application M.ε fixed tail e
          residual-member = exact-type-member
            (S.Catalogue.remaining (S.Catalogue.prefix (S.Catalogue.fixed h g) k) (S.U d) e) sR cR
            target-context target-env remaining
            (related-remaining prefix-related (S.U d) tail (Witnesses.type-member refl) e)
          member = substituted-member-point γ w sR σ
            target-context target-env ν agreement remaining residual-member
        in
          cong (D.decode {γ} rank) output-path
          ∙ Eval.exposed fixed tail (StageRaw.cut (StageRaw.fixed h) k d) literal e ν head out valid
              (stage-head-start γ (St.sort-tail h k e d) environment)
              (AdaptedChains.Adapt.chain model decoder application (St.index e) head (TargetTuple.arguments prefix ν) out chain)
          ∙ uT (M.subTy remaining ν) T
              (Witnesses.TypeMember.membership member) pT

      domain-exposure-point γ w h g j e σ ds t p A (S.domain-target-with sR cR) χ =
        tuple-run-point γ w (S.Catalogue.prefix (S.Catalogue.domain-telescope (S.Catalogue.fixed h g) j) e) σ
          (S.subTm (S.exposure (St.domain-prefix h j e) g) S.eps) ds χ
          (stage-head γ (St.domain-prefix h j e)) (path-value (refl {x = stage-head γ (St.domain-prefix h j e)}))

      domain-exposure-value γ w h g j e σ ds t p A cert θ cθ χ =
        domain-exposure-at γ w h g j e σ ds t p A cert θ cθ χ (env-unique θ) (recTm γ w t)
          (domain-exposure-point γ w h g j e σ ds t p A cert χ)
          (graph-guard γ w (St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j) (St.domain-rank (St.domain-ranks h) j) e) t p)
          (recTy γ w A) (snd (totalTy γ w A)) (uniqueTy γ w A)

      domain-exposure-at {Γ} γ w h g j e σ ds t p A (S.domain-target-with sR cR) θ S.domain-context χ uniqueEnv V eV native-valid T pT uT =
        let
          rank = St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j) (St.domain-rank (St.domain-ranks h) j) e
          original = DirectStages.Stages.fixed model decoder application M.ε h
          fixed = TargetTel.domain original j
          tail = DirectStages.Stages.domain-type model decoder application M.ε original j
          prefix = TargetTel.prefix fixed e
          source = S.Catalogue.prefix (S.Catalogue.domain-telescope (S.Catalogue.fixed h g) j) e
          original-related = fixed-related M.ε refl h g
          domain-related = related-domain original-related j
          related = related-prefix domain-related e
          target-context = TargetTel.end prefix
          target-env = related-end related
          aligned = align-sub σ γ (recSub γ w σ) target-context target-env uniqueEnv
          ν = fst aligned
          agreement = snd aligned
          head = stage-head γ (St.domain-prefix h j e)
          out = tuple-run source (recSub γ w σ) head
          output-path = eV
          valid = sym (cong (M.tyOf {γ}) output-path) ∙ native-valid
          environment = NativeSubstitution.sub-images (N.rawSub (TargetTuple.base-sub prefix ν))
          chain = tuple-chain-aligned γ w related σ ν agreement
            (S.subTm (S.exposure (St.domain-prefix h j e) g) S.eps) ds χ head
            (stage-tuple-head-member γ w (St.domain-prefix h j e) g source σ ds χ)
          literal = DirectStages.Stages.Agreement.domain-full model decoder application M.ε codes h j
          remaining = DirectStages.Stages.remaining model decoder application M.ε fixed tail e
          residual-member = exact-type-member
            (S.Catalogue.remaining (S.Catalogue.domain-telescope (S.Catalogue.fixed h g) j)
              (S.Catalogue.domain-type (S.Catalogue.fixed h g) j) e) sR cR
            target-context target-env remaining
            (related-remaining domain-related (S.Catalogue.domain-type (S.Catalogue.fixed h g) j)
              tail (related-domain-member original-related j) e)
          member = substituted-member-point γ w sR σ
            target-context target-env ν agreement remaining residual-member
        in
          cong (D.decode {γ} rank) output-path
          ∙ Eval.exposed fixed tail (StageRaw.domain-telescope (StageRaw.fixed h) j) literal e ν head out valid
              (stage-head-start γ (St.domain-prefix h j e) environment)
              (AdaptedChains.Adapt.chain model decoder application (St.index e) head (TargetTuple.arguments prefix ν) out chain)
          ∙ uT (M.subTy remaining ν) T
              (Witnesses.TypeMember.membership member) pT

    abstract
      classifier-direct-member γ w (Basis.K a b) g =
        related-fold (fixed-related γ w (Basis.K a b) g)
          (S.Catalogue.tail (Basis.K a b) g)
          (DirectStages.Stages.tail model decoder application γ (Basis.K a b))
          (fixed-tail-member γ w (Basis.K a b) g)
      classifier-direct-member γ w (Basis.P a b) g =
        related-fold (fixed-related γ w (Basis.P a b) g)
          (S.Catalogue.tail (Basis.P a b) g)
          (DirectStages.Stages.tail model decoder application γ (Basis.P a b))
          (fixed-tail-member γ w (Basis.P a b) g)
      classifier-direct-member γ w (Basis.S a b c) g = s-certificate γ w a b c g
      classifier-direct-member γ w (Basis.I1 a) g = Witnesses.type-member (Rel.I1-member γ a)
      classifier-direct-member γ w (Basis.I6 a b) g = Witnesses.type-member (Rel.I6-member γ a)
      classifier-direct-member γ w (Basis.I7 a b) g = Witnesses.type-member (Rel.I7-member γ a)
      classifier-direct-member γ w (Basis.P3 a b c) g = Witnesses.type-member (Rel.P3-member γ a)

      classifier-native-agrees γ w h g t A S.classifier-target T p =
        member-equal {S.empty} {Basis.rank h} (S.classifierType h g) γ w
          T (classifier-direct-type γ h) p (classifier-direct-member γ w h g)

      classifier-native-code γ w h g t A cert T p =
        cong code (classifier-native-agrees γ w h g t A cert T p)
        ∙ classifier-direct-code γ h

      classifier-native-body γ w h g t A S.classifier-target = Class.classifier-code {γ} h

      classifier-value γ w h g t p A cert =
        FiniteD.decode-beta {γ} (Basis.rank h) (recTm γ w t)
          (graph-guard γ w (Basis.rank h) t p) (recTy γ w A)
          ∣ NativeInversion.beta-path
              (classifier-native-body γ w h g t A cert
                ∙ sym (classifier-native-code γ w h g t A cert (recTy γ w A) (snd (totalTy γ w A)))) ∣₁

    abstract
      s-certificate : (γ : M.Con) (w : fst (ConGraph S.empty γ)) (a b c : Nat)
        (g : S.Template.Guards a b c)
        → (Witnesses.TypeMember ConGraph TyGraph RankedGraph) (S.Template.typeOfS a b c g) γ w (SD.Type.value γ a b c)
      s-certificate γ w a b c g@(pB , pC , pCx , pCw , pG , pD , pDx) =
        related-fold (fixed-related γ w (Basis.S a b c) g)
          (S.Catalogue.tail (Basis.S a b c) g)
          (DirectStages.Stages.tail model decoder application γ (Basis.S a b c))
          (fixed-tail-member γ w (Basis.S a b c) g)

      S-native-type γ w a b c guards D target T p =
        type-via {γ} {Raw.sRank a b c} (fst (soriginal {γ} a b c))
          (s-type γ a b c) (SD.Type.value γ a b c) T
          (snd (soriginal {γ} a b c)) (sym (s-shape-agrees γ a b c))
          (classifier-native-agrees γ w (Basis.S a b c) guards
            (S.classifier (Basis.S a b c) guards) D
            (s-classifier-target target) T p)


    abstract
      ap-edge {Γ} γ w d F X mf mx =
        let a = S.Ap.domainRank d
            b = S.Ap.codomainRank d
            A = S.Ap.domain d
            B = S.Ap.codomain d
            T = recTy γ w A
            z = extend-env Γ A γ w T (snd (totalTy γ w A))
            U = recTy (M.ext γ T) z B
        in a , b , T , U ,
          pi-guard γ w A B (M.tyOf {γ} F)
            (transport (λ i → RankedGraph (S.Ap.functionType d i) γ w (M.tyOf {γ} F)) mf) ,
          H.pair-member-guard {γ} {γ} {a} T (TyGraph A γ w) (snd (totalTy γ w A)) (uniqueTy γ w A)
            (M.id {γ}) X
            (transport (λ i → RankedGraph (S.Ap.argumentType d i) γ w (M.tyOf {γ} X)) mx) , refl

    abstract
      s-endpoints {Γ} γ w {head} a b c guards sp f g x df dg dx fx gx fxgx p u v
        (S.s-beta-target-with head′ cert) H e q = q (Witnesses.term-member
          (exact-term-member γ w head head′ cert H
            (point-graph-type γ w head′ H (exact-term-value γ w head head′ cert H e))))

      s-equation γ w a b c guards sp f g x df dg dx fx gx fxgx p u v target =
        s-endpoints γ w a b c guards sp f g x df dg dx fx gx fxgx p u v target
          (s-head γ a b c) (path-value (refl {x = s-head γ a b c}))
          (s-value γ w a b c guards sp f g x df dg dx fx gx fxgx)

    abstract
      p3-value γ w a b c A dA pA pP =
        let h = p3-head γ a b c
            vA = recTm γ w A
            out = Ap.apply {γ} h vA
            mh = p3-head-member γ a b c
        in FiniteD.P3 {γ} a b c h vA out (graph-guard γ w a A pA)
          (ap-universe γ w A dA h mh (suc (suc a)) pP) (p3-head-start γ a b c)
          (ap-chain γ w A dA h mh zero (λ ()) out refl)

    abstract
      i1-equation γ w a sp x dx p u v S.i1-target = i1-value γ w a sp x dx

    abstract
      k-value γ w a b sp x y dx dy =
        let spA = fst (S.spineData sp)
            A = fst (snd (S.spineData spA))
            dA = snd (snd (S.spineData spA))
            B = fst (snd (S.spineData sp))
            dB = snd (snd (S.spineData sp))
            h = k-head γ a b
            vA = recTm γ w A
            vB = recTm γ w B
            vx = recTm γ w x
            vy = recTm γ w y
            mh = k-head-member γ a b
            fA = Ap.apply {γ} h vA
            mA = ap-member γ w A dA h mh
            fAB = Ap.apply {γ} fA vB
            mAB = ap-member γ w B dB fA mA
            fABx = Ap.apply {γ} fAB vx
            mABx = ap-member γ w x dx fAB mAB
            out = Ap.apply {γ} fABx vy
        in Finite.K {γ} a b h vA vB vx vy out (k-head-start γ a b)
          (ap-chain γ w A dA h mh 3 (λ i → R.caseFin i vB (Finite.args2 vx vy)) out
            (ap-chain γ w B dB fA mA 2 (Finite.args2 vx vy) out
              (ap-chain γ w x dx fAB mAB 1 (λ i → R.caseFin i vy (λ ())) out
                (ap-chain γ w y dy fABx mABx zero (λ ()) out refl))))
    abstract
      k-equation γ w a b sp x y dx dy p u v S.k-beta-target = k-value γ w a b sp x y dx dy

    abstract
      i7-value γ w a b sp x dx =
        let A = fst (snd (S.spineData sp))
            dA = snd (snd (S.spineData sp))
            h = i7-head γ a b
            vA = recTm γ w A
            vx = recTm γ w x
            prefix = Ap.apply {γ} h vA
            out = Ap.apply {γ} prefix vx
            mh = i7-head-member γ a b
            mp = ap-member γ w A dA h mh
        in Finite.I7 {γ} a b h vA vx out (M.univ {γ} b) (i7-head-start γ a b) (universe-body γ b)
          (ap-chain γ w A dA h mh 1 (λ i → R.caseFin i vx (λ ())) out
            (ap-chain γ w x dx prefix mp zero (λ ()) out refl))
    abstract
      i7-equation γ w a b sp x dx p u v S.i7-beta-target = i7-value γ w a b sp x dx

    code-reflection γ w r t u pt pu e = Equality.DecoderReflection.reflects model decoder codes
      {γ} r (recTm γ w t) (recTm γ w u) (graph-guard γ w r t pt) (graph-guard γ w r u pu)
      (λ i → recTy γ w (e i))

    K-native-type γ w a b A cert T p = type-via {γ} {Raw.kRank a b}
      (Const.K {γ} a b) (KP.KType {γ} a b) (KD.KType {γ} a b) T
      (Const.K-type {γ} a b) (KD.agrees {γ} a b ∙ KPR.K-agrees {γ} a b)
      (classifier-native-agrees γ w (Basis.K a b) tt (S.classifier (Basis.K a b) tt) A
        (k-classifier-target cert) T p)
    P-native-type γ w a b A cert T p = type-via {γ} {suc (suc a)}
      (Const.P {γ} a b) (KP.PType {γ} a b) (KPR.PType {γ} a b) T
      (Const.P-type {γ} a b) (KPR.P-agrees {γ} a b)
      (classifier-native-agrees γ w (Basis.P a b) tt (S.classifier (Basis.P a b) tt) A
        (p-classifier-target cert) T p)

    abstract
      represented-equation γ w ν A B t u rt ru e =
        LiteralEquality.equation (λ i → recTm γ w (ν i)) A B (recTm γ w t) (recTm γ w u) e
          (rep-sound γ w ν A t rt) (rep-sound γ w ν B u ru)

    head-agreement γ w (Ann.base (Ann.K a b)) g = refl
    head-agreement γ w (Ann.base (Ann.P a b)) g = refl
    head-agreement γ w (Ann.base (Ann.S a b c)) g = refl
    head-agreement γ w (Ann.classifier h) g = refl
    head-agreement γ w (Ann.stage s) g = refl
    head-agreement γ w (Ann.I1 a) g = refl
    head-agreement γ w (Ann.I6 a b) g = refl
    head-agreement γ w (Ann.I7 a b) g = refl
    head-agreement γ w (Ann.P3 a b c) g = refl

    atom-representation γ w μ (Ann.base (Ann.K a b)) g =
      RepOps.atom μ (Ann.base (Ann.K a b)) (point M.ε (Ann.base (Ann.K a b))) (point-code M.ε (Ann.base (Ann.K a b)))
    atom-representation γ w μ (Ann.base (Ann.P a b)) g =
      RepOps.atom μ (Ann.base (Ann.P a b)) (point M.ε (Ann.base (Ann.P a b))) (point-code M.ε (Ann.base (Ann.P a b)))
    atom-representation γ w μ (Ann.base (Ann.S a b c)) g =
      RepOps.atom μ (Ann.base (Ann.S a b c)) (point M.ε (Ann.base (Ann.S a b c))) (point-code M.ε (Ann.base (Ann.S a b c)))
    atom-representation γ w μ (Ann.classifier h) g =
      RepOps.atom μ (Ann.classifier h) (point M.ε (Ann.classifier h)) (point-code M.ε (Ann.classifier h))
    atom-representation γ w μ (Ann.stage s) g =
      RepOps.atom μ (Ann.stage s) (point M.ε (Ann.stage s)) (point-code M.ε (Ann.stage s))
    atom-representation γ w μ (Ann.I1 a) g =
      RepOps.atom μ (Ann.I1 a) (point M.ε (Ann.I1 a)) (point-code M.ε (Ann.I1 a))
    atom-representation γ w μ (Ann.I6 a b) g =
      RepOps.atom μ (Ann.I6 a b) (point M.ε (Ann.I6 a b)) (point-code M.ε (Ann.I6 a b))
    atom-representation γ w μ (Ann.I7 a b) g =
      RepOps.atom μ (Ann.I7 a b) (point M.ε (Ann.I7 a b)) (point-code M.ε (Ann.I7 a b))
    atom-representation γ w μ (Ann.P3 a b c) g =
      RepOps.atom μ (Ann.P3 a b c) (point M.ε (Ann.P3 a b c)) (point-code M.ε (Ann.P3 a b c))
    head-code γ w (Ann.base (Ann.K a b)) g = point-code γ (Ann.base (Ann.K a b))
    head-code γ w (Ann.base (Ann.P a b)) g = point-code γ (Ann.base (Ann.P a b))
    head-code γ w (Ann.base (Ann.S a b c)) g = point-code γ (Ann.base (Ann.S a b c))
    head-code γ w (Ann.classifier h) g = point-code γ (Ann.classifier h)
    head-code γ w (Ann.stage s) g = point-code γ (Ann.stage s)
    head-code γ w (Ann.I1 a) g = point-code γ (Ann.I1 a)
    head-code γ w (Ann.I6 a b) g = point-code γ (Ann.I6 a b)
    head-code γ w (Ann.I7 a b) g = point-code γ (Ann.I7 a b)
    head-code γ w (Ann.P3 a b c) g = point-code γ (Ann.P3 a b c)
    fixed-head-code γ w h g f S.fixed-head = head-code γ w h g

    rep-sound γ w ν A t rt = rep-sound-at γ w ν A t rt
      (λ i → recTm γ w (ν i)) (λ i → ∣ NativeTyping.beta-refl {t = body (recTm γ w (ν i))} ∣₁)

    rep-sound-at γ w ν .(Syntax.universe i) .(S.univ i) (S.rep-universe i) μ e =
      RepOps.universe μ i
    rep-sound-at γ w ν .(Syntax.var i) .(ν i) (S.rep-variable i) μ e = e i
    rep-sound-at {Γ = Γ} γ w ν .(Syntax.atom h) .(S.subTm (S.atomTerm h g) S.eps) (S.rep-atom h g) μ e =
      atom-representation {Γ = Γ} γ w μ h g
    rep-sound-at {Γ = Γ} γ w ν .(Syntax.application a b D E f x) t
      (S.rep-application a b {D} {E} {f} {x} {D′} {E′} {f′} {x′} rD rE rf rx pD pE dEx pEx pf px) μ e =
      let T = D.decode {γ} a (recTm γ w D′)
          ξ = M.ext γ T
          U = D.decode {ξ} b (Ap.apply {ξ}
            (M.subTm {ξ} {γ} (recTm γ w E′) (native-weak T)) (native-fresh T))
      in RepOps.application-step μ a b D E f x
        (recTm γ w f′) (recTm γ w x′) T U
        (singleton-product-guard {γ} {a} {b} T
          (λ V → D.decode {M.ext γ V} b (Ap.apply {M.ext γ V}
            (M.subTm {M.ext γ V} {γ} (recTm γ w E′) (native-weak V)) (native-fresh V)))
          (M.tyOf {γ} (recTm γ w f′))
          (transport (λ i → RankedGraph (pf i) γ w (M.tyOf {γ} (recTm γ w f′))) (graph-type γ w f′)))
        (H.pair-member-guard {γ} {γ} {a} T (Image.Singleton M.ty-isSet T)
          (refl {x = T}) (λ V W p q → p ∙ sym q) (M.id {γ}) (recTm γ w x′)
          (transport (λ i → RankedGraph (px i) γ w (M.tyOf {γ} (recTm γ w x′))) (graph-type γ w x′)))
        (rep-sound-at γ w ν f f′ rf μ e) (rep-sound-at γ w ν x x′ rx μ e)

    fresh-body {a = a} γ w sD =
      let T = recTy γ w sD
          ξ = M.ext γ T
      in cong (λ σ → body (M.sndS {ξ} {γ} {a} {T} σ))
        (substRefl {B = M.Sub ξ} (M.id {ξ})) ∙ Codes.q-code T
    old-body {a = a} γ w sD t =
      let T = recTy γ w sD
          ξ = M.ext γ T
      in cong (λ σ → body (M.subTm {ξ} {γ} (recTm γ w t) (M.fstS {ξ} {γ} {a} {T} σ)))
        (substRefl {B = M.Sub ξ} (M.id {ξ})) ∙ Codes.weaken-body T (recTm γ w t)
    environment-extension γ w ν sD = funExt (λ i → St.fin-cases
      (λ i → body (recTm (M.ext γ (recTy γ w sD)) (extended γ w sD) (S.extendEnv ν sD i))
        ≡ R.liftSubstitution (λ j → body (recTm γ w (ν j))) i) i
      (fresh-body γ w sD) (λ j → old-body γ w sD (ν j)))

    ExtensionMeaning : (k : Nat) → FS.Fin k → Set
    ExtensionMeaning zero i = Unit
    ExtensionMeaning (suc n) i = ∀ {Γ a} (γ : M.Con) (w : fst (ConGraph Γ γ))
      (ν : FS.Fin n → S.Tm Γ) (sD : S.Ty Γ a)
      (fresh : Representation.Meaning
        (native-extend (recTy γ w sD) (λ j → recTm γ w (ν j)))
        (Syntax.var FS.fzero)
        (recTm (M.ext γ (recTy γ w sD)) (extended γ w sD) (S.extendEnv ν sD FS.fzero)))
      (old : (j : FS.Fin n) → Representation.Meaning
        (native-extend (recTy γ w sD) (λ j → recTm γ w (ν j)))
        (Syntax.var (FS.fsuc j))
        (recTm (M.ext γ (recTy γ w sD)) (extended γ w sD) (S.extendEnv ν sD (FS.fsuc j))))
      → Representation.Meaning (native-extend (recTy γ w sD) (λ j → recTm γ w (ν j)))
          (Syntax.var i) (recTm (M.ext γ (recTy γ w sD)) (extended γ w sD) (S.extendEnv ν sD i))
    extension-meaning : ∀ {k} (i : FS.Fin k) → ExtensionMeaning k i
    extension-meaning FS.fzero γ w ν sD fresh old = fresh
    extension-meaning (FS.fsuc j) γ w ν sD fresh old = old j

    literal-sound {a = a} {sD} γ w (S.literal-image ν A F B u f b rA pA eA rF rB im p) =
      let T = recTy γ w sD
          ξ = M.ext γ (recTy γ w sD)
          z = extended γ w sD
          nu = λ i → recTm γ w (ν i)
          mu = native-extend T nu
          domain = PT.map (λ e → NativeTyping.beta-trans e
            (NativeInversion.beta-path (sym (FiniteD.decoded-code a (recTm γ w u) (graph-guard γ w a u pA))
              ∙ cong code (cong (recTy γ w) eA)))) (rep-sound γ w ν A u rA)
      in Representation.literal-image T nu mu A F B (recTm γ w f) (recTm ξ z b) im domain
        (native-extension-code T nu) (rep-sound γ w ν F f rF)
        (rep-sound-at ξ z (S.extendEnv ν sD) B b rB mu (λ i → extension-meaning i γ w ν sD
          ∣ NativeTyping.beta-refl {t = body (native-fresh T)} ∣₁
          (λ j → ∣ NativeTyping.beta-refl {t = body (M.subTm (nu j) (native-weak T))} ∣₁)))

    image-equation {sD = sD} {f} {g} {b} {c} γ w p q e =
      let ξ = M.ext γ (recTy γ w sD)
          z = extended γ w sD
      in Representation.image-path (recTy γ w sD) (recTm γ w f) (recTm γ w g)
        (recTm ξ z b) (recTm ξ z c) (literal-sound γ w p) (literal-sound γ w q)
        (cong (recTm ξ z) e)

    rebuild-equation γ w h g f v fixed rv = Representation.reconstruction h
      (recTm γ w f) (recTm γ w v)
      (fixed-head-code γ w h g f fixed)
      (rep-sound-at γ w S.emptyEnv (Canonical.canonical h) v rv (λ ()) (λ ()))
