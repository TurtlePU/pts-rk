{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalStageAgreement where

open import PTSPrelude
import CatalogueBasis as Basis
import CatalogueStages as St
import CombinatoryNormalAlgebra as N
import CombinatoryNormalValues as V
import CombinatoryNormalTelescopes as T
import CombinatoryNormalTelescopeSemantics as Sem
import CombinatoryNormalCatalogueTelescopes as Table
import CombinatoryNormalDistribution as S
import CombinatoryNormalDistributionReadback as SProof
import CombinatoryNormalClassifierAgreement as Classifier
import NativeTyping as Native
import NativeCatalogueTelescope as NT
import NativeCatalogueAtoms as NA
import NativeCombinators as NC

abstract
  fixed-native : (h : Basis.Atom) → Sem.native (Table.fixed h) ≡ NT.fixed h
  fixed-native (Basis.K a b) = refl
  fixed-native (Basis.P a b) = refl
  fixed-native (Basis.S a b c) = Sem.fold-injective (Sem.native (Table.fixed (Basis.S a b c))) (NT.fixed (Basis.S a b c))
    (sym (Sem.fold-exact (Table.fixed (Basis.S a b c)))
      ∙ Classifier.agrees (S.Distribution.term a b c) (NC.S a b c) (NC.SType a b c)
        (SProof.Distribution.exact a b c) (NC.S-typed Native.empty a b c) (NC.SType-normal {n = zero} a b c))
  fixed-native (Basis.I1 a) = refl
  fixed-native (Basis.I6 a b) = refl
  fixed-native (Basis.I7 a b) = refl
  fixed-native (Basis.P3 a b c) = refl

  classifier-exact : (h : Basis.Atom) → N.read-term (V.Value.term (Table.classifier h)) ≡ NA.classifier h
  classifier-exact h = Sem.fold-exact (Table.fixed h) ∙ cong NT.term (fixed-native h) ∙ NT.fixed-exact h

  stage-exact : (s : St.Scheme) → N.read-term (V.Value.term (Table.stage s)) ≡ NT.subject s
  stage-exact (St.full h e) = Sem.exposed-exact (Table.fixed h) e
    ∙ cong (λ ts → NT.exposed ts e) (fixed-native h)
  stage-exact (St.sort-tail h k e d) = Sem.exposed-exact (T.cut (Table.fixed h) k d) e
    ∙ cong (λ ts → NT.exposed ts e) (Sem.native-cut (Table.fixed h) k d
      ∙ cong (λ ts → NT.cut ts k d) (fixed-native h))
  stage-exact (St.domain-prefix h j e) = Sem.exposed-exact (T.domain (Table.fixed h) j) e
    ∙ cong (λ ts → NT.exposed ts e) (Sem.native-domain (Table.fixed h) j
      ∙ cong (λ ts → NT.domain-telescope ts j) (fixed-native h))
