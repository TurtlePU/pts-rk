{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNominalReadout where

-- Finish the raw readout from the scalar point equations of a completed
-- context-relative fold. No raw represented-program typing is supplied.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (J; substRefl; ~_)
open import FiniteSyntax using (fzero)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
import Cubical.HITs.PropositionalTruncation as PT
import StrongCombinatory as C
import AnnotatedCombinatorySource as Annotated
import CombinatoryLogical as Logical
import CombinatoryNativeAnnotations as Ann
import CombinatoryNativeAtomTyping as AtomTyping
import CombinatoryScopedReadout as Scoped
import CombinatoryRealizationRawSoundness as Sound
import NominalOperations as N
import NominalStructure as Nominal
import NominalOriginalReadout as Original
import NormalizedNaturalModel as Context
import NormalizedInference as Inference
import NativeTyping as Native
import NativeSubstitution as Substitution
import NativeInversion as Inversion
import NativeAlgebra as Algebra
import BoundedReduction as Raw
private module S = Annotated.CatalogueSource

private
  cast : {m n : Nat} → m ≡ n → Native.Term m → Native.Term n
  cast = subst Native.Term

  cast-beta : {m n : Nat} (p : m ≡ n) {t u : Native.Term m}
    → Native.Beta t u → Native.Beta (cast p t) (cast p u)
  cast-beta {m} p = J (λ n p → {t u : Native.Term m}
    → Native.Beta t u → Native.Beta (cast p t) (cast p u))
    (λ {t} {u} z → subst (λ q → Native.Beta (fst q) (snd q))
      (λ i → substRefl {B = Native.Term} t (~ i) , substRefl {B = Native.Term} u (~ i)) z) p

  cast-universe : {m n : Nat} (p : m ≡ n) (r : Nat) → cast p (Raw.U r) ≡ Raw.U r
  cast-universe {m} p r = J (λ n p → cast p (Raw.U r) ≡ Raw.U r)
    (substRefl {B = Native.Term} {x = m} (Raw.U r)) p

  cast-atom : {m n : Nat} (p : m ≡ n) (h : Annotated.CatalogueAtom)
    → cast p (Ann.expand (S.atom h)) ≡ Ann.expand (S.atom h)
  cast-atom {m} p h = J (λ n p → cast p (Ann.expand (S.atom h)) ≡ Ann.expand (S.atom h))
    (substRefl {B = Native.Term} {x = m} (Ann.expand (S.atom h))) p

module Finish
  (Graph : C.Con → N.Con → Set)
  (type : ∀ {Γ r} (γ : N.Con) → Graph Γ γ → C.Ty Γ r → N.Ty γ r)
  (term : ∀ {Γ} (γ : N.Con) → Graph Γ γ → C.Tm Γ → N.Tm γ)
  (empty : Graph C.empty N.ε)
  (extended : ∀ {Γ r} (γ : N.Con) (w : Graph Γ γ) (A : C.Ty Γ r)
    → Graph (C.ext Γ A) (N.ext γ (type γ w A)))
  (preserves : ∀ {Γ r} (γ : N.Con) (w : Graph Γ γ) (t : C.Tm Γ) (A : C.Ty Γ r)
    → C.tyOf t ≡ (r , A) → N.tyOf (term γ w t) ≡ (r , type γ w A))
  (universe-type : ∀ {Γ} (γ : N.Con) (w : Graph Γ γ) (r : Nat)
    → Nominal.code (type γ w (C.U r)) ≡ Raw.U r)
  (decoded : ∀ {Γ} (γ : N.Con) (w : Graph Γ γ) (r : Nat) (D : C.Tm Γ)
    (p : C.tyOf D ≡ (zero , C.U r))
    → Nominal.code (type γ w (C.El r D p)) ≡ Nominal.body (term γ w D))
  (product : ∀ {Γ a b} (γ : N.Con) (w : Graph Γ γ) (A : C.Ty Γ a) (B : C.Ty (C.ext Γ A) b)
    → Nominal.code (type γ w (C.Pi A B)) ≡ Raw.pi (Nominal.code (type γ w A))
        (Nominal.code (type (N.ext γ (type γ w A)) (extended γ w A) B)))
  (fresh : ∀ {Γ r} (γ : N.Con) (w : Graph Γ γ) (A : C.Ty Γ r)
    → Nominal.body (term (N.ext γ (type γ w A)) (extended γ w A) (C.q A)) ≡ Raw.var fzero)
  (weaken : ∀ {Γ r} (γ : N.Con) (w : Graph Γ γ) (A : C.Ty Γ r) (t : C.Tm Γ)
    → Nominal.body (term (N.ext γ (type γ w A)) (extended γ w A) (C.subTm t (C.wk A)))
        ≡ Raw.shift (Nominal.body (term γ w t)))
  (universe-term : ∀ {Γ} (γ : N.Con) (w : Graph Γ γ) (r : Nat)
    → Nominal.body (term γ w (C.univ r)) ≡ Raw.U r)
  (atom : ∀ {Γ} (γ : N.Con) (w : Graph Γ γ) (h : Annotated.CatalogueAtom)
    → ∥ Native.Beta (Ann.expand (S.atom h))
        (Nominal.body (term γ w (C.subTm (Annotated.catalogue-closed h) C.eps))) ∥₁)
  (application : ∀ {Γ} (γ : N.Con) (w : Graph Γ γ) {f x : C.Tm Γ} (d : C.Ap f x)
    → ∥ Native.Beta (Raw.app (Nominal.body (term γ w f)) (Nominal.body (term γ w x)))
        (Nominal.body (term γ w (C.runAp d))) ∥₁) where

  module Scope = Scoped.Contexts Graph type empty extended
  module Terms = Scope.Terms term fresh weaken

  module At {Γ : C.Con} (γ : N.Con) (w : Graph Γ γ) where
    private
      ctx : Native.Context (Context.length (N.rawCon γ))
      ctx = Context.context (N.rawCon γ)
      subject : C.Tm Γ → Native.Term (Context.length (N.rawCon γ))
      subject t = Nominal.body (term γ w t)

    typed : ∀ {r} (t : C.Tm Γ) (A : C.Ty Γ r) → C.tyOf t ≡ (r , A)
      → Native.Typ ctx (subject t) (Nominal.code (type γ w A))
    typed t A p = Original.at (term γ w t) (type γ w A) (preserves γ w t A p)

    application-meaning : (a b : Nat) (D E f x : C.Tm Γ)
      (pD : C.tyOf D ≡ (zero , C.U a))
      (pE : C.tyOf E ≡ (suc a , C.Pi (C.El a D pD) (C.U b)))
      (pf : C.tyOf f ≡ (max (suc a) b , C.Pi (C.El a D pD)
        (Logical.productFamily a b (D , pD) (E , pE))))
      (px : C.tyOf x ≡ (a , C.El a D pD))
      → Sound.ApplicationMeaning ctx a b (subject D) (subject E) (subject f) (subject x)
          (subject (C.runAp (C.makeAp {f = f} {x = x} (C.El a D pD)
            (Logical.productFamily a b (D , pD) (E , pE)) pf px)))
    application-meaning a b D E f x pD pE pf px = record
      { domain = hD
      ; family = hE
      ; function = hf
      ; argument = hx
      ; computes = Original.recover-beta (Context.wellformed (N.rawCon γ))
          (Native.application hf hx) (Inference.body-normal (N.rawTm (term γ w (C.runAp d))))
          (application γ w d)
      }
      where
      A = C.El a D pD
      B = Logical.productFamily a b (D , pD) (E , pE)
      δ = N.ext γ (type γ w A)
      v = extended γ w A
      d = C.makeAp {f = f} {x = x} A B pf px
      e = Logical.PInstance.dBx a b D E pD pE
      pe = Logical.PInstance.family-type a b D E pD pE
      hD : Native.Typ ctx (subject D) (Raw.U a)
      hD = subst (Native.Typ ctx (subject D)) (universe-type γ w a) (typed D (C.U a) pD)
      hE : Native.Typ ctx (subject E) (Raw.pi (subject D) (Raw.U b))
      hE = subst (Native.Typ ctx (subject E))
        (product γ w A (C.U b) ∙ cong₂ Raw.pi (decoded γ w a D pD) (universe-type δ v b))
        (typed E (C.Pi A (C.U b)) pE)
      hx : Native.Typ ctx (subject x) (subject D)
      hx = subst (Native.Typ ctx (subject x)) (decoded γ w a D pD) (typed x A px)
      hOpen : Native.Typ (Native.extend ctx (subject D))
        (Raw.app (Raw.shift (subject E)) (Raw.var fzero)) (Raw.U b)
      hOpen = Native.application (Substitution.weakening hE) (Native.lookup-var fzero)
      family-beta : ∥ Native.Beta (Raw.app (Raw.shift (subject E)) (Raw.var fzero))
        (Nominal.code (type δ v B)) ∥₁
      family-beta = PT.map (λ z → Native.beta-trans
        (Inversion.beta-path (sym (cong₂ Raw.app (weaken γ w A E) (fresh γ w A))))
        (Native.beta-trans z (Inversion.beta-path (sym (decoded δ v b (C.runAp e) pe)))))
        (application δ v e)
      hf : Native.Typ ctx (subject f)
        (Raw.pi (subject D) (Raw.app (Raw.shift (subject E)) (Raw.var fzero)))
      hf = Original.recover-typing (Context.wellformed (N.rawCon γ)) _ _
        (PT.map (λ z → Native.conversion (typed f (C.Pi A B) pf) (Native.product hD hOpen)
          (Native.beta-trans (Inversion.beta-path (product γ w A B))
            (Algebra.beta-pi (Inversion.beta-path (decoded γ w a D pD)) (Native.beta-sym z)))) family-beta)


  universe-law : ∀ {n} (Ω : S.Context n) (r : Nat)
    → Native.Beta (Raw.U r) (Terms.subject Ω (C.univ r))
  universe-law Ω r = Inversion.beta-path (sym
    (cong (cast (Scope.scope Ω)) (universe-term (fst (Scope.environment Ω)) (snd (Scope.environment Ω)) r)
      ∙ cast-universe (Scope.scope Ω) r))

  atom-law : ∀ {n} (Ω : S.Context n) (h : Annotated.CatalogueAtom)
    → Native.Beta (Ann.expand (S.atom h))
      (Terms.subject Ω (C.subTm (Annotated.catalogue-closed h) C.eps))
  atom-law Ω h = Native.beta-trans (Inversion.beta-path (sym (cast-atom (Scope.scope Ω) h)))
    (cast-beta (Scope.scope Ω)
      (Original.recover-beta (Context.wellformed (N.rawCon γ))
        (AtomTyping.atom-typed (Context.context (N.rawCon γ)) h)
        (Inference.body-normal (N.rawTm (term γ w (C.subTm (Annotated.catalogue-closed h) C.eps))))
        (atom γ w h)))
    where
    γ = fst (Scope.environment Ω)
    w = snd (Scope.environment Ω)

  readout : Sound.Readout
  readout = record
    { context = Scope.context
    ; wellformed = Scope.wellformed
    ; subject = Terms.subject
    ; sorted = λ Ω r D p → Terms.universe-typing Ω r D
        (preserves (fst (Scope.environment Ω)) (snd (Scope.environment Ω)) D (C.U r) p)
        (universe-type (fst (Scope.environment Ω)) (snd (Scope.environment Ω)) r)
    ; decoded-typing = λ Ω r D t pD pt → Terms.decoded-typing Ω r D t pD
        (preserves (fst (Scope.environment Ω)) (snd (Scope.environment Ω)) t (C.El r D pD) pt)
        (decoded (fst (Scope.environment Ω)) (snd (Scope.environment Ω)) r D pD)
    ; universe = universe-law
    ; atom = atom-law
    ; free = λ Ω i → Inversion.beta-path (sym (Terms.variable-code Ω i))
    ; application = λ Ω a b D E f x pD pE pf px → Scoped.cast-meaning (Scope.scope Ω)
        (At.application-meaning (fst (Scope.environment Ω)) (snd (Scope.environment Ω)) a b D E f x pD pE pf px)
    }
