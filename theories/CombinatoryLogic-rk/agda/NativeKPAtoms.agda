{-# OPTIONS --cubical --safe --guardedness #-}
module NativeKPAtoms where
open import PTSPrelude
import NominalOperations as N
import NativeNominalModel as Model
import NativeNominalCodes as Codes
import NativeNominalTyping as Typing
import NominalCatalogueAtoms as Interface
import NominalKPTypes as Types
import NominalStructure
import NormalizedModelAtoms as A
import NativeCombinators as Raw

module Template (Γ : N.Con) (a b : Nat) where
  originalK : Typing.At Γ (N.ty {Γ} {Raw.kRank a b} (A.KType (N.rawCon Γ) a b))
  originalK = Typing.wrap {Γ} {Raw.kRank a b} (A.KType (N.rawCon Γ) a b) (A.K (N.rawCon Γ) a b)
  originalP : Typing.At Γ (N.ty {Γ} {suc (suc a)} (A.PType (N.rawCon Γ) a b))
  originalP = Typing.wrap {Γ} {suc (suc a)} (A.PType (N.rawCon Γ) a b) (A.P (N.rawCon Γ) a b)
  K P : N.Tm Γ
  K = fst originalK
  P = fst originalP
  abstract
    K-type : NominalStructure.Structure.tyOf Model.native K
      ≡ (Raw.kRank a b , Types.Types.KType Model.native {Γ} a b)
    K-type = Interface.Change.type-along Model.native {Γ} {Raw.kRank a b}
      {t = K} {A = N.ty (A.KType (N.rawCon Γ) a b)}
      {B = Types.Types.KType Model.native {Γ} a b}
      (snd originalK) (Types.Comparison.K-agrees Model.native Codes.native {Γ} a b)
    P-type : NominalStructure.Structure.tyOf Model.native P
      ≡ (suc (suc a) , Types.Types.PType Model.native {Γ} a b)
    P-type = Interface.Change.type-along Model.native {Γ} {suc (suc a)}
      {t = P} {A = N.ty (A.PType (N.rawCon Γ) a b)}
      {B = Types.Types.PType Model.native {Γ} a b}
      (snd originalP) (Types.Comparison.P-agrees Model.native Codes.native {Γ} a b)
  K-code : NominalStructure.body K ≡ Raw.K a b
  K-code = refl
  P-code : NominalStructure.body P ≡ Raw.P a b
  P-code = refl
