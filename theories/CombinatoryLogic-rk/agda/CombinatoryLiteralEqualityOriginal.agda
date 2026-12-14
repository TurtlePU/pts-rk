{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryLiteralEqualityOriginal where

-- The normal declaration environment is constructed from ANY original
-- well-formed context. No canonical context or normalization witness is an
-- extra hypothesis of finite source equality completeness.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import CombinatoryAnnotatedCode as A
import CombinatoryNativeAnnotations as Ann
import CombinatoryNativeContextQuotation as Context
import CombinatoryCheckedNormal as Checked
import CombinatoryLiteralPatterns as P
import CombinatoryLiteralEquality as E
import CombinatoryLiteralEqualityNormalization as Equality
import NativeTyping as Native
import NativeSubstitution as Sub
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom

change-context : ∀ {n} {Γ Δ : Native.Context n} {t : T.Code n}
  → ((i : Fin n) → Native.Typ Δ (Raw.var i) (Native.lookup Γ i))
  → Ann.Coherent Γ t → Ann.Coherent Δ t
change-context h (Ann.universe i) = Ann.universe i
change-context h (Ann.atom a) = Ann.atom a
change-context h (Ann.free i) = Ann.free i
change-context h (Ann.application cD cE cf cx hD hE hf hx) = Ann.application
  (change-context h cD) (change-context h cE) (change-context h cf) (change-context h cx)
  (Sub.typed-identity h hD) (Sub.typed-identity h hE) (Sub.typed-identity h hf) (Sub.typed-identity h hx)

complete : ∀ {n} {Γ : Native.Context n} {t u : T.Code n}
  → Native.WellFormed Γ → Ann.Coherent Γ t → Ann.Coherent Γ u
  → Native.Beta (Ann.expand t) (Ann.expand u) → E._≈_ (P.erase t) (P.erase u)
complete wf ct cu eq =
  let context = Context.contextualize wf
      target = Context.ContextWitness.target context
      identity = Context.ContextWitness.identity context
  in Equality.complete (Checked.wellformed target) (Context.declarations target)
    (change-context identity ct) (change-context identity cu) eq
