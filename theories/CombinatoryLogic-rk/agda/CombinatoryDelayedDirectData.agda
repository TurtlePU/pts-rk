{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedDirectData where
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import BoundedReduction as R
import CombinatoryExpansionTyping as E
import CombinatoryExpansionSubstitutions as S
import CombinatoryExpansionActions as Action
import CombinatoryDelayedExpansion as X
import CombinatoryDelayedDirectPoints as Point
private variable n m l : Nat

equal-path : {t u : E.Shape n} → t ≡ u → E.Equal t u
equal-path {t = t} p = subst (E.Equal t) p E.reflexivity
map-at : (σ : Fin m → E.Shape n) (τ : E.Images m l) (i : Fin l)
  → E.at (X.map σ τ) i ≡ R.replace σ (E.at τ i)
map-at σ E.nil ()
map-at σ (E.cons t τ) i = St.fin-cases
  (λ i → E.at (X.map σ (E.cons t τ)) i ≡ R.replace σ (E.at (E.cons t τ) i))
  i refl (map-at σ τ)
action-identity : (t : E.Shape n) → R.replace (E.at (X.tabulate n R.var)) t ≡ t
action-identity {n} t = S.replace-cong _ R.var (Point.tabulate-at n R.var) t ∙ S.replace-id t
action-compose : (σ : E.Images n m) (τ : E.Images m l) (t : E.Shape l)
  → R.replace (E.at σ) (R.replace (E.at τ) t) ≡ R.replace (E.at (X.map (E.at σ) τ)) t
action-compose σ τ t = Action.replace-compose (E.at τ) (E.at σ) t
  ∙ S.replace-cong _ _ (λ i → sym (map-at (E.at σ) τ i)) t
tabulate-at = Point.tabulate-at
