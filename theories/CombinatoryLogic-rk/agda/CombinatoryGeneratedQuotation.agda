{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryGeneratedQuotation where

-- Original-term adequacy enriched with INDEPENDENT generated normal
-- derivations. This is structural quotation, not the executable evaluator.
open import PTSPrelude
import CombinatoryNormalDeduction as G
import CombinatoryNormalDeductionSound as Sound
import CombinatoryNormalContextData as Data
import CombinatoryNormalContexts as Context
import CombinatoryNormalAlgebra as N
import CombinatoryNormalContextOperations as Op
import CombinatoryNormalValues as V
import CombinatoryNormalDeclarations as D
import CombinatoryNormalProductView as View
import CombinatoryNormalProductViewData as ViewData
import CombinatoryMetadataUniqueness as Unique
import CombinatoryCanonicalMetadata as Canon
import CombinatoryCanonicalInputs as Inputs
import DependentStrongImages as Strong
import NativeTyping as Native
import NativeInversion as Inversion
import NativePreservation as Preservation
import NativeConfluence as Confluence
import BoundedReduction as Raw
private variable n r s : Nat
private variable Γ : Data.Telescope n

record Quoted (Γ : Data.Telescope n) (t : Native.Term n) : Set where
  constructor quoted
  field
    value : V.Value (Context.decode Γ) (Data.declarations Γ)
    generated : G.Has Γ (V.Value.rank value) (V.classifier value) (V.code value)
    forward : Raw.Steps t (N.read-term (V.Value.term value))

private
  type-code : (A : N.Type (Context.decode Γ) (Data.declarations Γ) r)
    (B : N.Type (Context.decode Γ) (Data.declarations Γ) s)
    → Native.Beta (N.read-type A) (N.read-type B) → N.Type.code A ≡ N.Type.code B
  type-code A B eq = Unique.unique refl
    (N.TypeEvidence.canonical (N.Type.evidence A)) (N.TypeEvidence.canonical (N.Type.evidence B))
    (N.TypeEvidence.proper (N.Type.evidence A)) (N.TypeEvidence.proper (N.Type.evidence B))
    (Confluence.normal-beta-unique
      (Strong.readback-normal (Inputs.strong (Canon.normal (N.TypeEvidence.canonical (N.Type.evidence A)))))
      (Strong.readback-normal (Inputs.strong (Canon.normal (N.TypeEvidence.canonical (N.Type.evidence B))))) eq)

module Sorted {n : Nat} {Γ : Data.Telescope n} (wf : G.Good Γ) {t : Native.Term n}
  (q : Quoted Γ t) (r : Nat) (h : Native.Typ (Context.decode Γ) t (Raw.U r)) where
  private
    typing = Preservation.subject-reductions (Context.wellformed (Sound.context wf)) h (Quoted.forward q)
    old = Quoted.value q
  domain = D.as-type old r typing
  form : G.Form Γ r (N.Type.code domain)
  form = G.decode (G.conversion (Quoted.generated q) (G.universe r)
    (type-code (V.Value.type old) (N.universe r)
      (Inversion.uniqueness (N.TermEvidence.typed (N.Term.evidence (V.Value.term old))) typing)))

private
  module Apply {n : Nat} {Γ : Data.Telescope n} (wf : G.Good Γ)
    {f x A : Native.Term n} {B : Native.Term (suc n)}
    (qf : Quoted Γ f) (qx : Quoted Γ x)
    (hf : Native.Typ (Context.decode Γ) f (Raw.pi A B)) (hx : Native.Typ (Context.decode Γ) x A) where
    native-wf = Context.wellformed (Sound.context wf)
    nf = Quoted.value qf
    nx = Quoted.value qx
    nf-typed = N.TermEvidence.typed (N.Term.evidence (V.Value.term nf))
    f-typed = Preservation.subject-reductions native-wf hf (Quoted.forward qf)
    classifier-equal = Inversion.uniqueness nf-typed f-typed
    viewed = ViewData.expose (V.Value.type nf) classifier-equal
    view = ViewData.Product.value viewed
    domain = View.Product.domain view
    family = View.Product.family view
    classifier = N.product domain family
    function = N.convert {A = V.Value.type nf} classifier (Inversion.beta-path (View.Product.read view)) (V.Value.term nf)
    argument-typed = Native.conversion (Preservation.subject-reductions native-wf hx (Quoted.forward qx))
      (N.TypeEvidence.sorted (N.Type.evidence domain))
      (Native.beta-sym (fst (Confluence.pi-injective
        (Native.beta-trans (Native.beta-sym (Inversion.beta-path (View.Product.read view))) classifier-equal))))
    argument = D.at-type nx domain argument-typed
    type = N.instantiate native-wf domain family argument
    term : N.Term type
    term = N.application native-wf domain family function argument
    gd = G.domain (G.classifier (Quoted.generated qf)) (ViewData.Product.view viewed)
    gb = G.family (G.classifier (Quoted.generated qf)) (ViewData.Product.view viewed)
    gf = G.conversion (Quoted.generated qf) (G.product gd gb) (ViewData.Product.code viewed)
    gx = G.conversion (Quoted.generated qx) gd (type-code (V.Value.type nx) domain
      (Inversion.uniqueness (N.TermEvidence.typed (N.Term.evidence (V.Value.term nx))) argument-typed))
    output : Quoted Γ (Raw.app f x)
    output = quoted (V.value (View.Product.family-rank view) type term) (G.application gd gb gf gx)
      (Raw.steps-trans (Raw.steps-app (Quoted.forward qf) (Quoted.forward qx))
        (N.Application.forwards native-wf domain family function argument))

reify : (wf : G.Good Γ) (t : Native.Term n) {T : Native.Term n}
  → Native.Typ (Context.decode Γ) t T → Quoted Γ t
reify wf (Raw.U i) h = quoted (V.value zero (N.universe zero) (N.as-term (N.universe i)))
  (G.code (G.universe i)) Raw.done
reify {Γ = Γ} wf (Raw.var i) h = quoted
  (V.value _ (N.normal-type _ (Sound.Meaning.classifier meaning))
    (N.normal-term _ (Sound.Meaning.subject meaning))) (G.lookup i) Raw.done
  where meaning = Sound.term-sound wf (G.lookup i)
reify {Γ = Γ} wf (Raw.pi A B) h with Inversion.pi-inversion h
... | a , b , hA , hB , eq =
  let qa = reify wf A hA
      domain = Sorted.domain wf qa a hA
      gd = Sorted.form wf qa a hA
      wf-body = G.extend wf gd
      declaration = Context.read-code (N.Type.code domain)
      change = Native.beta-trans (Confluence.steps-beta (Quoted.forward qa))
        (Inversion.beta-path (sym (Context.read-code-correct (N.TypeEvidence.canonical (N.Type.evidence domain)))))
      body-typing = Preservation.context-last-change hA change hB
      qb = reify wf-body B body-typing
      family = Sorted.domain wf-body qb b body-typing
      gb = Sorted.form wf-body qb b body-typing
      product = N.product domain (Op.type-at (Context.context Γ (Sound.context wf)) domain family)
  in quoted (V.value zero (N.universe (max (suc a) b)) (N.as-term product)) (G.code (G.product gd gb))
    (Raw.steps-pi (Quoted.forward qa) (Quoted.forward qb))
reify {Γ = Γ} wf (Raw.lam A t) h with Inversion.lam-inversion h
... | a , B , hA , ht , eq =
  let qa = reify wf A hA
      domain = Sorted.domain wf qa a hA
      gd = Sorted.form wf qa a hA
      wf-body = G.extend wf gd
      change = Native.beta-trans (Confluence.steps-beta (Quoted.forward qa))
        (Inversion.beta-path (sym (Context.read-code-correct (N.TypeEvidence.canonical (N.Type.evidence domain)))))
      body-typing = Preservation.context-last-change hA change ht
      qt = reify wf-body t body-typing
      body = Quoted.value qt
      family = Op.type-at (Context.context Γ (Sound.context wf)) domain (V.Value.type body)
      term = N.function domain (Op.term-at (Context.context Γ (Sound.context wf)) domain (V.Value.term body))
  in quoted (V.value (max (suc a) (V.Value.rank body)) (N.product domain family) term)
    (G.function gd (G.classifier (Quoted.generated qt)) (Quoted.generated qt))
    (Raw.steps-lam (Quoted.forward qa) (Quoted.forward qt))
reify wf (Raw.app f x) h with Inversion.app-inversion h
... | A , B , hf , hx , eq = Apply.output wf (reify wf f hf) (reify wf x hx) hf hx
