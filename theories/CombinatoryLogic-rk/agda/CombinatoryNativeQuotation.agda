{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNativeQuotation where

-- Original-source adequacy: structural recursion on annotated native TERMS,
-- with original typing as a parameter. The principal normal evaluator remains
-- the independent binder-free traversal; this map constructs its witnesses.
open import PTSPrelude
import CombinatoryAnnotatedBracket as C
import CombinatoryNormalAlgebra as N
import CombinatoryNormalValues as V
import CombinatoryNormalDeclarations as D
import CombinatoryNormalDeclarationExtension as Extension
import CombinatoryNormalProductView as View
import NativeTyping as Native
import NativeInversion as Inversion
import NativePreservation as Preservation
import NativeConfluence as Confluence
import BoundedReduction as Raw
private variable n : Nat

record Quoted (Γ : Native.Context n) (Δ : C.Context n) (t : Native.Term n) : Set where
  constructor quoted
  field
    value : V.Value Γ Δ
    forward : Raw.Steps t (N.read-term (V.Value.term value))

private
  module Apply {n : Nat} {Γ : Native.Context n} {Δ : C.Context n}
    (wf : Native.WellFormed Γ) {f x A : Native.Term n} {B : Native.Term (suc n)}
    (qf : Quoted Γ Δ f) (qx : Quoted Γ Δ x)
    (hf : Native.Typ Γ f (Raw.pi A B)) (hx : Native.Typ Γ x A) where
    nf = Quoted.value qf
    nx = Quoted.value qx
    nf-typed = N.TermEvidence.typed (N.Term.evidence (V.Value.term nf))
    f-typed = Preservation.subject-reductions wf hf (Quoted.forward qf)
    classifier-equal = Inversion.uniqueness nf-typed f-typed
    view = View.expose (V.Value.type nf) classifier-equal
    domain = View.Product.domain view
    family = View.Product.family view
    classifier = N.product domain family
    function = N.convert {A = V.Value.type nf} classifier (Inversion.beta-path (View.Product.read view)) (V.Value.term nf)
    argument = D.at-type nx domain
      (Native.conversion (Preservation.subject-reductions wf hx (Quoted.forward qx))
        (N.TypeEvidence.sorted (N.Type.evidence domain))
        (Native.beta-sym (fst (Confluence.pi-injective
          (Native.beta-trans (Native.beta-sym (Inversion.beta-path (View.Product.read view))) classifier-equal)))))
    type = N.instantiate wf domain family argument
    term : N.Term type
    term = N.application wf domain family function argument
    output : Quoted Γ Δ (Raw.app f x)
    output = quoted (V.value (View.Product.family-rank view) type term)
      (Raw.steps-trans (Raw.steps-app (Quoted.forward qf) (Quoted.forward qx))
        (N.Application.forwards wf domain family function argument))

reify : {Γ : Native.Context n} {Δ : C.Context n} (t : Native.Term n) {T : Native.Term n}
  → Native.WellFormed Γ → D.Declarations Γ Δ → Native.Typ Γ t T → Quoted Γ Δ t
reify (Raw.U i) wf ds h = quoted (V.value zero (N.universe zero) (N.as-term (N.universe i))) Raw.done
reify (Raw.var i) wf ds h = quoted (D.lookup ds i) Raw.done
reify (Raw.pi A B) wf ds h with Inversion.pi-inversion h
... | a , b , hA , hB , eq =
  let qa = reify A wf ds hA
      domain = D.as-type (Quoted.value qa) a (Preservation.subject-reductions wf hA (Quoted.forward qa))
      body-typing = Preservation.context-last-change hA (Confluence.steps-beta (Quoted.forward qa)) hB
      wf-body = N.extension-wellformed wf domain
      qb = reify B wf-body (Extension.extend ds domain) body-typing
      family = D.as-type (Quoted.value qb) b (Preservation.subject-reductions wf-body body-typing (Quoted.forward qb))
  in quoted (V.value zero (N.universe (max (suc a) b)) (N.as-term (N.product domain family)))
    (Raw.steps-pi (Quoted.forward qa) (Quoted.forward qb))
reify (Raw.lam A t) wf ds h with Inversion.lam-inversion h
... | a , B , hA , ht , eq =
  let qa = reify A wf ds hA
      domain = D.as-type (Quoted.value qa) a (Preservation.subject-reductions wf hA (Quoted.forward qa))
      body-typing = Preservation.context-last-change hA (Confluence.steps-beta (Quoted.forward qa)) ht
      qt = reify t (N.extension-wellformed wf domain) (Extension.extend ds domain) body-typing
  in quoted (V.function domain (Quoted.value qt)) (Raw.steps-lam (Quoted.forward qa) (Quoted.forward qt))
reify (Raw.app f x) wf ds h with Inversion.app-inversion h
... | A , B , hf , hx , eq = Apply.output wf (reify f wf ds hf) (reify x wf ds hx) hf hx
