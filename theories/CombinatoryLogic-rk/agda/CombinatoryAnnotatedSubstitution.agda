{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryAnnotatedSubstitution where

-- The exact annotated S(5) output receives its five actual typed arguments
-- from the four bracket induction hypotheses and the supplied domain code.
open import PTSPrelude
import StrongCombinatory as C
import CatalogueBasis as Basis
import AnnotatedCombinatorySource as A
import CombinatoryAnnotatedBracket as Compiler
import CombinatoryPrefixReannotation as P
import CombinatoryTypedPackages as Q
import CombinatoryRealizedSpine as R
import CombinatoryHeadTyping as H
import CombinatoryTupleInputs as Inputs
import CombinatoryPrefixRealization as Prefix
import CombinatoryLogical as L
import CombinatoryAbstraction as Bracket
import CombinatorySInputFamilies as Families
import SCanonical as SC
import CombinatorySubstitutionLaw as Distribution
import CombinatorySPackage as SP
import CombinatoryTupleViews as Views

module PrefixResult {n : Nat} (Ω : A.CatalogueSource.Context n) (h : P.Head)
  (xs : P.Arguments n) (package : Q.Package C.empty)
  (σ : C.Sub (A.CatalogueSource.world Ω) (Q.context package))
  (certificate : R.Realization Ω h xs package σ) where
  value : C.Tm (A.CatalogueSource.world Ω)
  value = C.Catalogue.runTuple (Q.telescope package) σ
    (C.subTm (H.subject h) (C.eps {Γ = A.CatalogueSource.world Ω})) (R.sequence certificate)
  realizes : A.CatalogueSource.Realizes Ω (P.annotated h xs) value
  realizes = R.realized certificate
  sorted : C.tyOf value ≡ (Q.rank package , C.subTy (Q.tail package) σ)
  sorted = R.sorted certificate

  abstract
    sorted-as : (T : C.RankedTy (A.CatalogueSource.world Ω))
      → (Q.rank package , C.subTy (Q.tail package) σ) ≡ T
      → C.tyOf value ≡ T
    sorted-as T p = sorted ∙ p

module Substitution {n : Nat} (Ω : A.CatalogueSource.Context n) (a b c : Nat)
  (D E F f g : P.Code n)
  (D′ E′ F′ f′ g′ : C.Tm (A.CatalogueSource.world Ω))
  (rd : A.CatalogueSource.Realizes Ω D D′)
  (re : A.CatalogueSource.Realizes Ω E E′)
  (rF : A.CatalogueSource.Realizes Ω F F′)
  (rf : A.CatalogueSource.Realizes Ω f f′)
  (rg : A.CatalogueSource.Realizes Ω g g′)
  (pD : C.tyOf D′ ≡ (zero , C.U a))
  (bodyB : C.Tm (C.ext (A.CatalogueSource.world Ω) (C.El a D′ pD)))
  (pBodyB : C.tyOf bodyB ≡ (zero , C.U b))
  (pE : C.tyOf E′ ≡ (suc a , C.Pi (C.El a D′ pD) (C.U b)))
  (lawE : Bracket.Law (C.El a D′ pD) bodyB E′)
  (bodyC : C.Tm (C.ext (A.CatalogueSource.world Ω) (C.El a D′ pD)))
  (pBodyC : C.tyOf bodyC ≡ (suc b , C.Pi (C.El b bodyB pBodyB) (C.U c)))
  (pF : C.tyOf F′ ≡ (max (suc a) (suc b) ,
    C.Pi (C.El a D′ pD) (C.Pi (C.El b bodyB pBodyB) (C.U c))))
  (lawF : Bracket.Law (C.El a D′ pD) bodyC F′)
  (bodyf bodyg : C.Tm (C.ext (A.CatalogueSource.world Ω) (C.El a D′ pD)))
  (pBodyf : C.tyOf bodyf ≡ (max (suc b) c , C.Pi (C.El b bodyB pBodyB)
    (L.productFamily b c (bodyB , pBodyB) (bodyC , pBodyC))))
  (pBodyg : C.tyOf bodyg ≡ (b , C.El b bodyB pBodyB))
  (pf : C.tyOf f′ ≡ (max (suc a) (max (suc b) c) , C.Pi (C.El a D′ pD)
    (C.Pi (C.El b bodyB pBodyB) (L.productFamily b c (bodyB , pBodyB) (bodyC , pBodyC)))))
  (pg : C.tyOf g′ ≡ (max (suc a) b , C.Pi (C.El a D′ pD) (C.El b bodyB pBodyB)))
  (lawf : Bracket.Law (C.El a D′ pD) bodyf f′)
  (lawg : Bracket.Law (C.El a D′ pD) bodyg g′) where
  private
    Γ = A.CatalogueSource.world Ω
    module Canonical = SC.Canonical a b c
    module Package = SP.Five a b c
    module I = Inputs.Inputs Ω
    module First = Families.First a b c Canonical.pB D′ pD bodyB pBodyB E′ pE lawE
    module Third = First.Next F′ pF
    module Fourth = Third.Second Canonical.pC Canonical.pCx Canonical.pCw bodyC pBodyC lawF
    module Function = Fourth.Function f′ pf
    module Argument = Function.Argument g′ pg
    module Result = Argument.Result Canonical.pG Canonical.pD Canonical.pDx bodyg pBodyg lawg
    pD′ = L.universe-guard a (C.eps {Γ = Γ}) D′ pD
    inputs : I.Arguments (Views.view Package.telescope)
    inputs = I.snoc (I.snoc (I.snoc (I.snoc (I.snoc I.empty D D′ rd pD′)
      E E′ re First.pB′) F F′ rF Third.pC′) f f′ rf Function.pf′) g g′ rg Argument.pg′
    package : Q.Package C.empty
    package = Package.package
    abstract
      certificate : R.Realization Ω (P.original (Basis.S a b c)) (I.codes inputs) package (I.collect inputs)
      certificate = Prefix.realize Ω (I.codes inputs) (P.original (Basis.S a b c)) package Package.at-path
        (I.collect inputs) (Views.inputs-realize Ω Package.telescope inputs)
    module Output = PrefixResult Ω (P.original (Basis.S a b c)) (I.codes inputs) package (I.collect inputs) certificate

  body-application : C.Ap bodyf bodyg
  body-application = C.makeAp (C.El b bodyB pBodyB)
    (L.productFamily b c (bodyB , pBodyB) (bodyC , pBodyC)) pBodyf pBodyg
  body : C.Tm (C.ext (A.CatalogueSource.world Ω) (C.El a D′ pD))
  body = C.runAp body-application
  value : C.Tm (A.CatalogueSource.world Ω)
  value = Output.value
  realizes : A.CatalogueSource.Realizes Ω (Compiler.application a b c D E F f g) value
  realizes = Output.realizes
  sorted : C.tyOf value ≡ (max (suc a) c , C.Pi (C.El a D′ pD) (snd (C.apTy body-application)))
  sorted = Output.sorted-as (max (suc a) c , C.Pi (C.El a D′ pD) (snd (C.apTy body-application))) residual-path
    where
    residual-path : PathP (λ _ → C.RankedTy Γ)
      (Q.rank package , C.subTy (Q.tail package) (I.collect inputs))
      (max (suc a) c , C.Pi (C.El a D′ pD) (snd (C.apTy body-application)))
    residual-path = Result.packaged-output-ranked

  private
    module Computation (ds : C.Catalogue.TupleSpine (Q.telescope package) (I.collect inputs)
      (C.subTm (H.subject (P.original (Basis.S a b c))) (C.eps {Γ = Γ}))) where
      dD = fst ds
      dE = fst (snd ds)
      dF = fst (snd (snd ds))
      df = fst (snd (snd (snd ds)))
      dg = fst (snd (snd (snd (snd ds))))
      σ = I.collect inputs
      f₀ = C.sndS (C.fstS σ)
      g₀ = C.sndS σ
      f-path : f₀ ≡ f′
      f-path = cong C.sndS (C.beta-fst Function.σABCf g′ Argument.pg′)
        ∙ C.beta-snd-derived Third.σABC f′ Function.pf′
      g-path : g₀ ≡ g′
      g-path = C.beta-snd-derived Function.σABCf g′ Argument.pg′
      sp : C.Spine (C.subTm (SC.S a b c) (C.eps {Γ = Γ})) 3
      sp = C.step (C.step (C.step C.done
        (C.sndS (C.fstS (C.fstS (C.fstS (C.fstS σ))))) dD)
        (C.sndS (C.fstS (C.fstS (C.fstS σ)))) dE)
        (C.sndS (C.fstS (C.fstS σ))) dF
      module Distribute = Distribution.Distribution a b c Canonical.canonical
        (C.El a D′ pD) (C.El b bodyB pBodyB)
        (L.productFamily b c (bodyB , pBodyB) (bodyC , pBodyC))
        bodyf bodyg pBodyf pBodyg f₀ g₀
        (cong C.tyOf f-path ∙ pf) (cong C.tyOf g-path ∙ pg)
        (subst (Bracket.Law (C.El a D′ pD) bodyf) (sym f-path) lawf)
        (subst (Bracket.Law (C.El a D′ pD) bodyg) (sym g-path) lawg)
        sp df dg
      computes : Bracket.Law (C.El a D′ pD) body
        (C.Catalogue.runTuple (Q.telescope package) (I.collect inputs)
          (C.subTm (H.subject (P.original (Basis.S a b c))) (C.eps {Γ = Γ})) ds)
      computes = Distribute.law

  law : Bracket.Law (C.El a D′ pD) body value
  law = Computation.computes (R.sequence certificate)
