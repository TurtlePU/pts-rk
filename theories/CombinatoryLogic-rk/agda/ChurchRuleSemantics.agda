{-# OPTIONS --cubical --safe --guardedness #-}
module ChurchRuleSemantics where

-- Ordinary semantic induction for finite derivation trees. A model supplies
-- proved closure of each concrete rule; it is not a native no-junk principle.
open import PTSPrelude
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma.Base using (_×_)
open import FiniteSyntax using (Fin; fzero; fsuc)
open import CatalogueStages using (fin-cases)
import ChurchRuleSyntax as R
import CombinatoryDataTree as D
import ChurchRuleExtension as Extension
open import CombinatoryImageRules using (Tuple; []; _∷_; lookup)
private variable k l : Nat

Action : (D.Tree → Set) → R.Rule → Set
Action P r = (σ : Fin (R.variables r) → D.Tree)
  → ((i : Fin (R.premises r)) → P (R.value σ (R.premise r i)))
  → P (R.value σ (R.conclusion r))

record Model (P : D.Tree → Set) (rules : Fin k → R.Rule) : Set where
  field method : (i : Fin k) → Action P (rules i)
open Model public

interpret : {P : D.Tree → Set} {rules : Fin k → R.Rule}
  → Model P rules → ∀ {t} → R.Derivation rules t → P t
interpret M (R.apply i σ ps) = method M i σ (λ j → interpret M (ps j))

Methods : (D.Tree → Set) → Tuple R.Rule k → Set
Methods P [] = Unit
Methods P (r ∷ rs) = Action P r × Methods P rs

select : {P : D.Tree → Set} {rs : Tuple R.Rule k}
  → Methods P rs → (i : Fin k) → Action P (lookup rs i)
select {rs = []} ms ()
select {P = P} {rs = r ∷ rs} ms i = fin-cases
  (λ j → Action P (lookup (r ∷ rs) j)) i (fst ms) (select (snd ms))

from-methods : {P : D.Tree → Set} {rs : Tuple R.Rule k}
  → Methods P rs → Model P (lookup rs)
from-methods ms = record { method = select ms }

append : {P : D.Tree → Set} {rs : Tuple R.Rule k} {ss : Tuple R.Rule l}
  → Methods P rs → Methods P ss → Methods P (Extension.append rs ss)
append {rs = []} p q = q
append {rs = r ∷ rs} p q = fst p , append (snd p) q

-- A modular semantic projection may reuse an independently proved projection
-- of the same premise derivations. Both arguments are actual recursive
-- subderivations; no semantic hypothesis about the conclusion is supplied.
ProofAction : (P : D.Tree → Set) (rules : Fin k → R.Rule) → R.Rule → Set
ProofAction P rules r = (σ : Fin (R.variables r) → D.Tree)
  → ((i : Fin (R.premises r)) → R.Derivation rules (R.value σ (R.premise r i)))
  → ((i : Fin (R.premises r)) → P (R.value σ (R.premise r i)))
  → P (R.value σ (R.conclusion r))

record ProofModel (P : D.Tree → Set) (rules : Fin k → R.Rule) : Set where
  field proof-method : (i : Fin k) → ProofAction P rules (rules i)
open ProofModel public

interpret-proof : {P : D.Tree → Set} {rules : Fin k → R.Rule}
  → ProofModel P rules → ∀ {t} → R.Derivation rules t → P t
interpret-proof M (R.apply i σ ps) = proof-method M i σ ps (λ j → interpret-proof M (ps j))

ProofMethods : (D.Tree → Set) → (Fin l → R.Rule) → Tuple R.Rule k → Set
ProofMethods P rules [] = Unit
ProofMethods P rules (r ∷ rs) = ProofAction P rules r × ProofMethods P rules rs

select-proof : {P : D.Tree → Set} {rules : Fin l → R.Rule} {rs : Tuple R.Rule k}
  → ProofMethods P rules rs → (i : Fin k) → ProofAction P rules (lookup rs i)
select-proof {rs = []} ms ()
select-proof {P = P} {rules} {rs = r ∷ rs} ms i = fin-cases
  (λ j → ProofAction P rules (lookup (r ∷ rs) j)) i (fst ms) (select-proof (snd ms))

from-proof-methods : {P : D.Tree → Set} {rs : Tuple R.Rule k}
  → ProofMethods P (lookup rs) rs → ProofModel P (lookup rs)
from-proof-methods ms = record { proof-method = select-proof ms }

append-proof : ∀ {j} {P : D.Tree → Set} {rules : Fin j → R.Rule}
  {rs : Tuple R.Rule k} {ss : Tuple R.Rule l}
  → ProofMethods P rules rs → ProofMethods P rules ss → ProofMethods P rules (Extension.append rs ss)
append-proof {rs = []} p q = q
append-proof {rs = r ∷ rs} p q = fst p , append-proof (snd p) q
