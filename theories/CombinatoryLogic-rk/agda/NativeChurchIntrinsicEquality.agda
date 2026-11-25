{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchIntrinsicEquality where

-- One fixed135-method native family provides formation, every constructor,
-- and dependent elimination for all four sorts AND their finite equalities.
-- The original128 constructors embed without changing their data indices.
open import PTSPrelude
import CombinatoryIntrinsicRules as Old
import CombinatoryIntrinsicRuleProofs as OldProof
import CombinatoryIntrinsicEqualityRules as Rules
import CombinatoryIntrinsicEqualityProofs as Proof
import ChurchRuleExtension as Extension
import NativeChurchCertificateInterface as Interface

module Church = Interface.Table Rules.rules
open Church public
module Equalities = Church.Certificates Proof.Judgment Proof.index Proof.Certificate Proof.represented
module Formations = Church.Certificates OldProof.Judgment OldProof.index OldProof.Certificate
  (λ J p → Extension.extend Old.schemas Rules.new-schemas (OldProof.represented J p))
