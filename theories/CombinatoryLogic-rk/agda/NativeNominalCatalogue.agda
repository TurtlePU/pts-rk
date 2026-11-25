{-# OPTIONS --cubical --safe --guardedness #-}
module NativeNominalCatalogue where
open import PTSPrelude
import NominalCatalogueAtoms as Interface
import NominalCatalogueTypes as Types
import NativeNominalModel as Model
import NativeNominalCodes as Codes
import NativeNominalTyping as Typing
import NominalOperations as N
import NormalizedCatalogueAtoms as A
import CatalogueBasis as Basis

native : Interface.Atoms Model.native
native = record
  { I1 = λ {Γ} a → N.tm (fst (A.I1 (N.rawCon Γ) a))
  ; I6 = λ {Γ} a b → N.tm (fst (A.I6 (N.rawCon Γ) a b))
  ; I7 = λ {Γ} a b → N.tm (fst (A.I7 (N.rawCon Γ) a b))
  ; P3 = λ {Γ} a b c → N.tm (fst (A.P3 (N.rawCon Γ) a b c))
  ; I1-type = λ {Γ} a → Interface.Change.type-along Model.native {Γ} {Basis.rank (Basis.I1 a)}
      {t = N.tm (fst (A.I1 (N.rawCon Γ) a))}
      {A = N.ty (A.I1Type (N.rawCon Γ) a)}
      {B = Types.Types.I1Type Model.native {Γ} a}
      (Typing.guard {Γ} (A.I1Type (N.rawCon Γ) a) (fst (A.I1 (N.rawCon Γ) a)) (snd (A.I1 (N.rawCon Γ) a)))
      (Types.Comparison.I1-agrees Model.native Codes.native {Γ} a)
  ; I6-type = λ {Γ} a b → Interface.Change.type-along Model.native {Γ} {1}
      {t = N.tm (fst (A.I6 (N.rawCon Γ) a b))}
      {A = N.ty (A.I6Type (N.rawCon Γ) a)}
      {B = Types.Types.I6Type Model.native {Γ} a}
      (Typing.guard {Γ} (A.I6Type (N.rawCon Γ) a) (fst (A.I6 (N.rawCon Γ) a b)) (snd (A.I6 (N.rawCon Γ) a b)))
      (Types.Comparison.I6-agrees Model.native Codes.native {Γ} a)
  ; I7-type = λ {Γ} a b → Interface.Change.type-along Model.native {Γ} {suc a}
      {t = N.tm (fst (A.I7 (N.rawCon Γ) a b))}
      {A = N.ty (A.I7Type (N.rawCon Γ) a)}
      {B = Types.Types.I7Type Model.native {Γ} a}
      (Typing.guard {Γ} (A.I7Type (N.rawCon Γ) a) (fst (A.I7 (N.rawCon Γ) a b)) (snd (A.I7 (N.rawCon Γ) a b)))
      (Types.Comparison.I7-agrees Model.native Codes.native {Γ} a)
  ; P3-type = λ {Γ} a b c → Interface.Change.type-along Model.native {Γ} {1}
      {t = N.tm (fst (A.P3 (N.rawCon Γ) a b c))}
      {A = N.ty (A.P3Type (N.rawCon Γ) a)}
      {B = Types.Types.P3Type Model.native {Γ} a}
      (Typing.guard {Γ} (A.P3Type (N.rawCon Γ) a) (fst (A.P3 (N.rawCon Γ) a b c)) (snd (A.P3 (N.rawCon Γ) a b c)))
      (Types.Comparison.P3-agrees Model.native Codes.native {Γ} a)
  ; I1-code = λ {Γ} a → refl
  ; I6-code = λ {Γ} a b → refl
  ; I7-code = λ {Γ} a b → refl
  ; P3-code = λ {Γ} a b c → refl
  }
