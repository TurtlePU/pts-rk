{-# OPTIONS --cubical --safe --guardedness #-}
module NativeApplicationExamples where
open import PTSPrelude
open import NativeContextualApplication
import BoundedReduction as Raw
import NormalizedInference as I
import NormalizedFamilies as F
import NormalizedNaturalModel as M

function-type : S.Ty S.empty 1
function-type = S.Pi (S.U zero) (S.U zero)
ΓF : S.Con
ΓF = S.ext S.empty function-type
weakening : S.Sub ΓF S.empty
weakening = S.fstS S.id
function : S.Tm ΓF
function = S.sndS S.id
argument-type : S.Ty ΓF zero
argument-type = S.subTy (S.U zero) weakening
result-family : S.Ty (S.ext ΓF argument-type) zero
result-family = S.subTy (S.U zero) (S.lift weakening (S.U zero))
function-guard : S.tyOf function ≡ (1 , S.Pi argument-type result-family)
function-guard i = 1 , S.Pi-sub (S.U zero) (S.U zero) weakening i
argument-guard : (r : Nat) → S.tyOf (S.univ {ΓF} r)
  ≡ (zero , S.subTy argument-type S.id)
argument-guard r i = zero , (sym (S.U-sub zero weakening) ∙ sym (S.ty-id argument-type)) i
application : Nat → S.Tm ΓF
application r = S.app′ argument-type result-family function (S.univ r)
  function-guard (argument-guard r)

-- A neutral source function is really applied to the supplied universe code.
application-code : (r : Nat)
  → I.body (recTm (application r)) ≡ Raw.app (Raw.var Raw.fzero) (Raw.U r)
application-code r = refl

application-classifier-code : (r : Nat)
  → F.term (snd (M.tyOf {recCon ΓF} (recTm (application r)))) ≡ Raw.U zero
application-classifier-code r = refl
