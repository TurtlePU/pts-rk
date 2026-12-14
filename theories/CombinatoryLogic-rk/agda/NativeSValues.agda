{-# OPTIONS --cubical --safe --guardedness #-}
module NativeSValues where

import NominalSValues as Interface
import NativeNominalModel as Model
import NativeTotalDecoder as Decoder
import NativeTotalApplication as Application
import NativeNominalCodes as Codes
import NativeSAtom as Atom
import NominalSConstructor as Constructor

native : Interface.Values Model.native Decoder.native Application.native Codes.native
native = Constructor.Build.from-pair Model.native Decoder.native Application.native Codes.native
  (λ {Γ} a b c → Atom.Template.original Γ a b c)
  (λ {Γ} a b c → Atom.Template.code Γ a b c)
