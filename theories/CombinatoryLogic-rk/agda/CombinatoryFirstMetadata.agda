{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryFirstMetadata where

-- Actual source metadata for the first application of each fixed head.
-- Exposure equations supply its domain and dependent family; no native
-- typing/equality or general quotation premise enters these derivations.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Unit.Base using (tt)
open import StrongCombinatory hiding (done; step)
import CatalogueBasis as B
import SCanonical as SC
import SGuardIrrelevance as SG
import CatalogueStages as St
import CombinatoryClassifiers as F
import CombinatoryCatalogueApplication as Apps
open import CombinatoryLogical using (productFamily; El-cong)
open import CombinatoryTransport using (retargetAp; runAp-cong)
open import CombinatoryPiAlong
open Catalogue using (fixed; remaining; tail)

private variable Γ : Con

first : (h : B.Atom) → Fin (St.arity h)
first (B.K a b) = fzero
first (B.P a b) = fzero
first (B.S a b c) = fzero
first (B.I1 a) = fzero
first (B.I6 a b) = fzero
first (B.I7 a b) = fzero
first (B.P3 a b c) = fzero

level : B.Atom → Nat
level (B.K a b) = a
level (B.P a b) = a
level (B.S a b c) = a
level (B.I1 a) = a
level (B.I6 a b) = a
level (B.I7 a b) = a
level (B.P3 a b c) = a

rank : B.Atom → Nat
rank h = St.suffix-rank (St.domain-ranks h) (St.tail-rank h) (fsuc (first h))

rest : (h : B.Atom) → Ty (ext empty (U (level h))) (rank h)
rest h@(B.K a b) = remaining (fixed h (F.canonical h)) (tail h (F.canonical h)) (fsuc fzero)
rest h@(B.P a b) = remaining (fixed h (F.canonical h)) (tail h (F.canonical h)) (fsuc fzero)
rest h@(B.S a b c) = remaining (fixed h (F.canonical h)) (tail h (F.canonical h)) (fsuc fzero)
rest h@(B.I1 a) = remaining (fixed h (F.canonical h)) (tail h (F.canonical h)) (fsuc fzero)
rest h@(B.I6 a b) = remaining (fixed h (F.canonical h)) (tail h (F.canonical h)) (fsuc fzero)
rest h@(B.I7 a b) = remaining (fixed h (F.canonical h)) (tail h (F.canonical h)) (fsuc fzero)
rest h@(B.P3 a b c) = remaining (fixed h (F.canonical h)) (tail h (F.canonical h)) (fsuc fzero)

domain-code : B.Atom → Tm empty
domain-code h = exposure (St.domain-prefix h (first h) fzero) (F.canonical h)

family-code : B.Atom → Tm empty
family-code h = exposure (St.full h (fsuc (first h))) (F.canonical h)

domain-type : (h : B.Atom) → tyOf (domain-code h) ≡ (zero , U zero)
domain-type (B.K a b) = refl
domain-type (B.P a b) = refl
domain-type (B.S a b c) = refl
domain-type (B.I1 a) = refl
domain-type (B.I6 a b) = refl
domain-type (B.I7 a b) = refl
domain-type (B.P3 a b c) = refl

family-type : (h : B.Atom) → tyOf (family-code h) ≡ (1 , Pi (U (level h)) (U (rank h)))
family-type (B.K a b) = refl
family-type (B.P a b) = refl
family-type (B.S a b c) = refl
family-type (B.I1 a) = refl
family-type (B.I6 a b) = refl
family-type (B.I7 a b) = refl
family-type (B.P3 a b c) = refl

head-type : (h : B.Atom) → tyOf (Apps.basis-subject h (F.canonical h))
  ≡ (max 1 (rank h) , Pi (U (level h)) (rest h))
head-type h@(B.K a b) = Apps.basis-sorted h (F.canonical h) ∙ sym (Catalogue.fixed-classifier h (F.canonical h))
head-type h@(B.P a b) = Apps.basis-sorted h (F.canonical h) ∙ sym (Catalogue.fixed-classifier h (F.canonical h))
head-type h@(B.S a b c) = Apps.basis-sorted h (F.canonical h) ∙ sym (Catalogue.fixed-classifier h (F.canonical h))
head-type h@(B.I1 a) = Apps.basis-sorted h (F.canonical h) ∙ sym (Catalogue.fixed-classifier h (F.canonical h))
head-type h@(B.I6 a b) = Apps.basis-sorted h (F.canonical h) ∙ sym (Catalogue.fixed-classifier h (F.canonical h))
head-type h@(B.I7 a b) = Apps.basis-sorted h (F.canonical h) ∙ sym (Catalogue.fixed-classifier h (F.canonical h))
head-type h@(B.P3 a b c) = Apps.basis-sorted h (F.canonical h) ∙ sym (Catalogue.fixed-classifier h (F.canonical h))

D : B.Atom → Tm Γ
D h = subTm (domain-code h) eps

E : B.Atom → Tm Γ
E h = subTm (family-code h) eps

pD : (h : B.Atom) → tyOf (D {Γ} h) ≡ (zero , U zero)
pD h = cong (λ X → subRanked X eps) (domain-type h) ∙ λ i → zero , U-sub zero eps i

domain-decoded : (h : B.Atom) → El zero (D {Γ} h) (pD h) ≡ U (level h)
domain-decoded h@(B.K a b) = decode-exposure-domain h (F.canonical h) fzero fzero eps tt (pD h) ∙ U-sub a eps
domain-decoded h@(B.P a b) = decode-exposure-domain h (F.canonical h) fzero fzero eps tt (pD h) ∙ U-sub a eps
domain-decoded h@(B.S a b c) = decode-exposure-domain h (F.canonical h) fzero fzero eps tt (pD h) ∙ U-sub a eps
domain-decoded h@(B.I1 a) = decode-exposure-domain h (F.canonical h) fzero fzero eps tt (pD h) ∙ U-sub a eps
domain-decoded h@(B.I6 a b) = decode-exposure-domain h (F.canonical h) fzero fzero eps tt (pD h) ∙ U-sub a eps
domain-decoded h@(B.I7 a b) = decode-exposure-domain h (F.canonical h) fzero fzero eps tt (pD h) ∙ U-sub a eps
domain-decoded h@(B.P3 a b c) = decode-exposure-domain h (F.canonical h) fzero fzero eps tt (pD h) ∙ U-sub a eps

-- This specialized decoder accepts any actual ordinary application to the
-- projected tuple argument; its result guard is the ordinary universe type.
family-decoded : (h : B.Atom) (σ : Sub Γ (ext empty (U (level h))))
  (d : Ap (E h) (sndS σ)) (p : apTy d ≡ (zero , U (rank h)))
  → ElApp d (rank h) p ≡ subTy (rest h) σ
family-decoded h@(B.K a b) σ d p = decode-exposure-full h (F.canonical h) (fsuc fzero) σ (d , tt) p
family-decoded h@(B.P a b) σ d p = decode-exposure-full h (F.canonical h) (fsuc fzero) σ (d , tt) p
family-decoded h@(B.S a b c) σ d p = decode-exposure-full h (F.canonical h) (fsuc fzero) σ (d , tt) p
family-decoded h@(B.I1 a) σ d p = decode-exposure-full h (F.canonical h) (fsuc fzero) σ (d , tt) p
family-decoded h@(B.I6 a b) σ d p = decode-exposure-full h (F.canonical h) (fsuc fzero) σ (d , tt) p
family-decoded h@(B.I7 a b) σ d p = decode-exposure-full h (F.canonical h) (fsuc fzero) σ (d , tt) p
family-decoded h@(B.P3 a b c) σ d p = decode-exposure-full h (F.canonical h) (fsuc fzero) σ (d , tt) p

pE-base : (h : B.Atom) → tyOf (E {Γ} h) ≡ (1 , Pi (U (level h)) (U (rank h)))
pE-base h = cong (λ X → subRanked X eps) (family-type h)
  ∙ (λ i → 1 , Pi-sub (U (level h)) (U (rank h)) eps i)
  ∙ (λ i → 1 , Pi (subTy (U (level h)) eps) (U-sub (rank h) (lift eps (U (level h))) i))
  ∙ (λ i → 1 , Pi (U-sub (level h) eps i) (U (rank h)))

pE : (h : B.Atom) → tyOf (E {Γ} h)
  ≡ (1 , Pi (El zero (D h) (pD h)) (U (rank h)))
pE h = pE-base h ∙ λ i → 1 , Pi (sym (domain-decoded h) i) (U (rank h))

import CombinatoryLogical as Logical

module FirstApplication {Γ : Con} (h : B.Atom) where
  domain : Ty Γ zero
  domain = El zero (D h) (pD h)

  domain-path : subTy (U (level h)) (eps {Γ = Γ}) ≡ domain
  domain-path = U-sub (level h) eps ∙ sym (domain-decoded h)

  tuple : Sub (ext Γ domain) (ext empty (U (level h)))
  tuple = lift-along (U (level h)) eps domain domain-path

  private
    d₀ : Ap (subTm (E {Γ} h) (wk domain)) (q domain)
    d₀ = Logical.PInstance.dBx {Γ = Γ} zero (rank h) (D h) (E h) (pD h) (pE h)
    pd₀ : apTy d₀ ≡ (zero , U (rank h))
    pd₀ = Logical.PInstance.family-type {Γ = Γ} zero (rank h) (D h) (E h) (pD h) (pE h)

    family-weaken : subTm (E h) (wk domain) ≡ E h
    family-weaken = tm-comp (family-code h) eps (wk domain)
      ∙ cong (subTm (family-code h)) (eta-empty (comp eps (wk domain)))

    argument-path : q domain ≡ sndS tuple
    argument-path = sym (beta-snd-derived (comp eps (wk domain)) (q domain)
      (lift-along-guard (U (level h)) eps domain domain-path))

    d : Ap (E h) (sndS tuple)
    d = retargetAp d₀ family-weaken argument-path

    applied : runAp d₀ ≡ runAp d
    applied = runAp-cong d₀ d family-weaken argument-path refl

    pd : apTy d ≡ (zero , U (rank h))
    pd = sym (cong tyOf applied) ∙ pd₀

  family-path : productFamily zero (rank h) (D h , pD h) (E h , pE h)
    ≡ subTy (rest h) tuple
  family-path = El-cong (rank h) applied pd₀ pd ∙ family-decoded h tuple d pd

  pF : tyOf (subTm (Apps.basis-subject h (F.canonical h)) eps)
    ≡ (max 1 (rank h) , Pi domain
      (productFamily zero (rank h) (D h , pD h) (E h , pE h)))
  pF = cong (λ X → subRanked X eps) (head-type h)
    ∙ (λ i → max 1 (rank h) , sym (Pi-along (U (level h)) (rest h) eps domain domain-path) i)
    ∙ (λ i → max 1 (rank h) , Pi domain (sym family-path i))

import CombinatoryAnnotatedCode as Ann
import CombinatoryPrefixReannotation as Prefix
import AnnotatedCombinatorySource as Annotated
private module Source = Annotated.CatalogueSource
private module Syntax = Ann.Syntax Ann.CatalogueAtom

domain-label : B.Atom → Ann.CatalogueAtom
domain-label h = Ann.stage (St.domain-prefix h (first h) fzero)

family-label : B.Atom → Ann.CatalogueAtom
family-label h = Ann.stage (St.full h (fsuc (first h)))

head-label : B.Atom → Ann.CatalogueAtom
head-label h = Prefix.label (Prefix.original h)

head-agrees : (h : B.Atom) → Annotated.catalogue-closed (head-label h) ≡ Apps.basis-subject h (F.canonical h)
head-agrees (B.K a b) = refl
head-agrees (B.P a b) = refl
head-agrees (B.S a b c) = SG.S-guard-independent a b c
    (SC.Canonical.canonical a b c) (F.canonical (B.S a b c))
head-agrees (B.I1 a) = refl
head-agrees (B.I6 a b) = refl
head-agrees (B.I7 a b) = refl
head-agrees (B.P3 a b c) = refl

annotated-first : ∀ {n} (h : B.Atom) (x : Syntax.Code n)
  → Prefix.annotated (Prefix.original h) (Prefix.snoc Prefix.empty x)
    ≡ Syntax.application zero (rank h) (Syntax.atom (domain-label h))
      (Syntax.atom (family-label h)) (Syntax.atom (head-label h)) x
annotated-first (B.K a b) x = refl
annotated-first (B.P a b) x = refl
annotated-first (B.S a b c) x = refl
annotated-first (B.I1 a) x = refl
annotated-first (B.I6 a b) x = refl
annotated-first (B.I7 a b) x = refl
annotated-first (B.P3 a b c) x = refl

module RealizedFirst {n : Nat} (Θ : Source.Context n) (h : B.Atom) where
  private
    Ξ : Con
    Ξ = Source.world Θ
    module Step = FirstApplication {Ξ} h
    codomain : Ty (ext Ξ Step.domain) (rank h)
    codomain = productFamily zero (rank h) (D {Ξ} h , pD h) (E h , pE h)
    head : Tm Ξ
    head = subTm (Apps.basis-subject h (F.canonical h)) (eps {Γ = Ξ})

  application : (x : Tm Ξ) → tyOf x ≡ (zero , Step.domain) → Ap head x
  application x px = makeAp Step.domain codomain Step.pF px

  value : (x : Tm Ξ) → tyOf x ≡ (zero , Step.domain) → Tm Ξ
  value x px = runAp (application x px)

  realizes-node : {x : Syntax.Code n} {x′ : Tm Ξ}
    → Source.Realizes Θ x x′ → (px : tyOf x′ ≡ (zero , Step.domain))
    → Source.Realizes Θ (Syntax.application zero (rank h) (Syntax.atom (domain-label h))
      (Syntax.atom (family-label h)) (Syntax.atom (head-label h)) x) (value x′ px)
  realizes-node {x = x} {x′ = x′} dx px = Source.application-code {Γ = Θ} zero (rank h)
    {A = Syntax.atom (domain-label h)} {B = Syntax.atom (family-label h)}
    {f = Syntax.atom (head-label h)} {x = x}
    {A′ = D {Ξ} h} {B′ = E {Ξ} h} {f′ = head} {x′ = x′}
    (Source.atom-code {Γ = Θ} (domain-label h)) (Source.atom-code {Γ = Θ} (family-label h))
    (subst (Source.Realizes Θ (Syntax.atom (head-label h)))
      (cong (λ t → subTm t (eps {Γ = Ξ})) (head-agrees h)) (Source.atom-code {Γ = Θ} (head-label h)))
    dx (pD {Γ = Ξ} h) (pE {Γ = Ξ} h) Step.pF px

  realizes : {x : Syntax.Code n} {x′ : Tm Ξ}
    → Source.Realizes Θ x x′ → (px : tyOf x′ ≡ (zero , Step.domain))
    → Source.Realizes Θ (Prefix.annotated (Prefix.original h) (Prefix.snoc Prefix.empty x)) (value x′ px)
  realizes {x} {x′} dx px = subst (λ t → Source.Realizes Θ t (value x′ px))
    (sym (annotated-first h x)) (realizes-node {x = x} {x′ = x′} dx px)
