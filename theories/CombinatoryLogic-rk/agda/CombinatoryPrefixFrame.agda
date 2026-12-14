{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryPrefixFrame where

-- Both finite classifier cases share the same actual source domains,
-- residual family and independently derived decoding laws.
open import PTSPrelude
open import FiniteSyntax using (Fin; fsuc)
open import Cubical.Data.Maybe using (just)
import StrongCombinatory as C
import CatalogueStages as St
import CombinatoryPrefixReannotation as P
import CombinatoryHeadTyping as H
import CombinatoryTypedPackages as Q
import CombinatoryAppendPackage as AP
import CombinatoryMetadataPackages as M
import CombinatoryPrefixMetadata as O
import CombinatoryPrefixFamily as OF
import CombinatorySchemeMetadata as S
import CombinatorySchemeFamily as SF
import CombinatoryGivenPrefixMetadata as G
open import CombinatoryUniformFamily using (AppendedDecoder)
open import CombinatoryCatalogueSplit using (after-domain-exact)
open C.Catalogue using (Telescope; end; domain-telescope; domain-type)

module Frame (c : P.Classifier) (j : Fin (P.arity c)) where
  a b : Nat
  a = St.domain-rank (P.ranks c) j
  b = St.suffix-rank (P.ranks c) (P.tail-rank c) (fsuc j)
  Domains : Telescope C.empty (St.domain-prefix-ranks (P.ranks c) j)
  Domains = domain-telescope (H.telescope c) j
  Domain : C.Ty (end Domains) a
  Domain = domain-type (H.telescope c) j
  Result : C.Ty (C.ext (end Domains) Domain) b
  Result = after-domain-exact (H.telescope c) (H.tail c) j
  domain-package = Q.from Domains (C.U a)
  family-package = Q.from Domains (C.Pi Domain (C.U b))
  current-package = Q.from Domains (C.Pi Domain Result)
  next-package = AP.appended Domains Domain Result

private
  domain-agrees : (c : P.Classifier) (j : Fin (P.arity c)) → M.domain-package c j ≡ Frame.domain-package c j
  domain-agrees (P.original-type h) j = refl
  domain-agrees (P.prefix-sort h k d) j = refl
  family-agrees : (c : P.Classifier) (j : Fin (P.arity c)) → M.family-package c j ≡ Frame.family-package c j
  family-agrees (P.original-type h) j = refl
  family-agrees (P.prefix-sort h k d) j = refl
  current-agrees : (c : P.Classifier) (j : Fin (P.arity c)) → M.current-package c j ≡ Frame.current-package c j
  current-agrees (P.original-type h) j = refl
  current-agrees (P.prefix-sort h k d) j = refl
  next-agrees : (c : P.Classifier) (j : Fin (P.arity c)) → M.appended-package c j ≡ Frame.next-package c j
  next-agrees (P.original-type h) j = refl
  next-agrees (P.prefix-sort h k d) j = refl

domain-at : (c : P.Classifier) (j : Fin (P.arity c))
  → Q.at (P.classifier (P.domain c j)) (St.index j) ≡ just (Frame.domain-package c j)
domain-at c j = M.domain (M.all c j) ∙ cong just (domain-agrees c j)
family-at : (c : P.Classifier) (j : Fin (P.arity c))
  → Q.at (P.classifier (P.family c j)) (St.index j) ≡ just (Frame.family-package c j)
family-at c j = M.family (M.all c j) ∙ cong just (family-agrees c j)
current-at : (c : P.Classifier) (j : Fin (P.arity c))
  → Q.at c (St.index j) ≡ just (Frame.current-package c j)
current-at c j = M.current (M.all c j) ∙ cong just (current-agrees c j)
next-at : (c : P.Classifier) (j : Fin (P.arity c))
  → Q.at c (suc (St.index j)) ≡ just (Frame.next-package c j)
next-at c j = M.next (M.all c j) ∙ cong just (next-agrees c j)

domain-decoder : (c : P.Classifier) (j : Fin (P.arity c))
  → G.DomainDecoder (Frame.Domains c j) (Frame.Domain c j) (H.subject (P.domain c j))
domain-decoder (P.original-type h) j = O.decode-domain h j
domain-decoder (P.prefix-sort h k d) j = S.decode-domain h k j

family-decoder : (c : P.Classifier) (j : Fin (P.arity c))
  → AppendedDecoder (Frame.Domains c j) (Frame.Domain c j) (Frame.Result c j) (H.subject (P.family c j))
family-decoder (P.original-type h) j = OF.decode-appended h j
family-decoder (P.prefix-sort h k d) j = SF.decode-appended h k d j
