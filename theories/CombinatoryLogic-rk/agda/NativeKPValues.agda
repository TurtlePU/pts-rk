{-# OPTIONS --cubical --safe --guardedness #-}
module NativeKPValues where
import NominalKPValues as Interface
import NativeNominalModel as Model
import NativeKPAtoms as Atoms

native : Interface.Values Model.native
native = record
  { K = λ {Γ} a b → Atoms.Template.K Γ a b
  ; P = λ {Γ} a b → Atoms.Template.P Γ a b
  ; K-type = λ {Γ} a b → Atoms.Template.K-type Γ a b
  ; P-type = λ {Γ} a b → Atoms.Template.P-type Γ a b
  ; K-code = λ {Γ} a b → Atoms.Template.K-code Γ a b
  ; P-code = λ {Γ} a b → Atoms.Template.P-code Γ a b
  }
