{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRealizedBeta where

-- The actual all-annotation opening/substitution program preserves source
-- realization on a forward compiled-body certificate. No inverse typing or
-- cancellation of a source product equality is used.
open import PTSPrelude
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryAnnotatedCode as Code
import CombinatoryAnnotatedOpening as Opening
import CombinatoryAnnotatedOpeningLaws as Opens
import CombinatoryBracketCorrectness as Bracket
import CombinatoryRealizationSubstitution as Substitution
import CombinatoryRealizationUnique as Unique
import CombinatoryLogical as L
import CombinatoryTransport as T
private module S = A.CatalogueSource

module Compiled {n : Nat} (Ω : S.Context n) (a b : Nat)
  (D : S.Code n) (D′ : C.Tm (S.world Ω)) (rd : S.Realizes Ω D D′)
  (pd : C.tyOf D′ ≡ (zero , C.U a))
  (body : S.Code (suc n))
  (body′ : C.Tm (C.ext (S.world Ω) (C.El a D′ pd)))
  (rb : S.Realizes (S.extend Ω a D D′ rd pd) body body′)
  (B : C.Ty (C.ext (S.world Ω) (C.El a D′ pd)) b)
  (pb : C.tyOf body′ ≡ (b , B))
  (x : S.Code n) (x′ : C.Tm (S.world Ω)) (rx : S.Realizes Ω x x′)
  (px : C.tyOf x′ ≡ (a , C.El a D′ pd)) where
  private
    Γ = S.world Ω
    domain = C.El a D′ pd
    module Compile = Bracket.InContext Ω a D D′ rd pd
    compiled = Compile.compile rb
    module Single = Substitution.Single Ω a D D′ rd pd x x′ rx px
    guard = L.argument-guard domain x′ px

  program : S.Code n
  program = Compile.program body
  function : C.Tm Γ
  function = Compile.Result.value compiled
  function-realized : S.Realizes Ω program function
  function-realized = Compile.Result.realizes compiled
  function-typed : C.tyOf function ≡ (max (suc a) b , C.Pi domain B)
  function-typed = Compile.Result.sorted compiled ∙ cong (Bracket.abstract-type domain) pb

  application : C.Ap function x′
  application = C.ap a b domain B function-typed guard
  result : C.Tm Γ
  result = C.runAp application

  output : S.Code n
  output = Opening.apply program x
  output-exact : output ≡ Opening.replace (Opening.single x) body
  output-exact = cong (Opening.replace (Opening.single x))
    (Opens.open-compile Code.classifier-program (S.declaration Ω) a D body)

  substituted : C.Tm Γ
  substituted = C.subTm body′ Single.substitution
  substituted-realized : S.Realizes Ω output substituted
  substituted-realized = subst (λ code → S.Realizes Ω code substituted)
    (sym output-exact) (Single.realizes rb)

  computes : result ≡ substituted
  computes = sym (T.runAp-cong shifted application (C.tm-id function) refl refl)
    ∙ Compile.Result.law compiled C.id x′ guard shifted
      (T.apTy-cong shifted application (C.tm-id function) refl refl
        ∙ sym (cong (λ X → C.subRanked X Single.substitution) pb))
    where
    shifted : C.Ap (C.subTm function C.id) x′
    shifted = T.retargetAp application (sym (C.tm-id function)) refl

  realizes : S.Realizes Ω output result
  realizes = subst (S.Realizes Ω output) (sym computes) substituted-realized
  sorted : C.tyOf result ≡ (b , C.subTy B Single.substitution)
  sorted = refl

  -- Any other realization of this exact compiled code has the same value;
  -- its application is aligned without choosing a source representative.
  module Given (f : C.Tm Γ) (rf : S.Realizes Ω program f) where
    same-function : function ≡ f
    same-function = Unique.Catalogue.unique function-realized rf
    given-application : C.Ap f x′
    given-application = T.retargetAp application same-function refl
    same-result : result ≡ C.runAp given-application
    same-result = T.runAp-cong application given-application same-function refl refl
    given-realizes : S.Realizes Ω output (C.runAp given-application)
    given-realizes = subst (S.Realizes Ω output) same-result realizes
