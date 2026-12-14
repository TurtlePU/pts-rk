{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalTemplates where

-- A fixed classifier telescope and its term are assembled together. Binding
-- preserves their exact dependent index without comparing duplicated types.
open import PTSPrelude
import CatalogueStages as St
import CombinatoryAnnotatedBracket as C
import CombinatoryNormalAlgebra as N
import CombinatoryNormalValues as V
import CombinatoryNormalTelescopes as T
import NativeTyping as Native
import BoundedReduction as Raw
private variable n k r a : Nat

record Template (Γ : Native.Context n) (Δ : C.Context n) {k : Nat} (rs : St.Ranks k) (r : Nat) : Set where
  constructor template
  field
    telescope : T.Telescope Γ Δ rs r
    term : N.Term (T.fold telescope)

end : {Γ : Native.Context n} {Δ : C.Context n} {D : N.Type Γ Δ r}
  → N.Term D → Template Γ Δ St.[] r
end {D = D} t = template (T.end D) t

bind : {Γ : Native.Context n} {Δ : C.Context n} {rs : St.Ranks k}
  (D : N.Type Γ Δ a) → Template (N.native-extension D) (N.code-extension D) rs r
  → Template Γ Δ (a St.∷ rs) r
bind D t = template (T.bind D (Template.telescope t)) (N.function D (Template.term t))

value : {Γ : Native.Context n} {Δ : C.Context n} {rs : St.Ranks k}
  → Template Γ Δ rs r → V.Value Γ Δ
value {r = r} {rs = rs} t = V.value (St.product-rank rs r)
  (T.fold (Template.telescope t)) (Template.term t)

abstract
  forward-bind : {Γ : Native.Context n} {Δ : C.Context n} {rs : St.Ranks k}
    (D : N.Type Γ Δ a) (t : Template (N.native-extension D) (N.code-extension D) rs r)
    (s : Native.Term (suc n)) → Raw.Steps s (N.read-term (Template.term t))
    → Raw.Steps (Raw.lam (N.read-type D) s) (N.read-term (Template.term (bind D t)))
  forward-bind D t s p = Raw.steps-lam Raw.done p
