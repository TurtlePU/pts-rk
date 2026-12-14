{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchClassifierProjection where

-- Read the rank/type payload of a Has judgment. This is a fixed native
-- projection, NOT type inference or a no-junk claim about arbitrary trees.
-- Its input/data rank shift is explicit and independent of proof depth.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import ChurchRuleSyntax as Rule
import ChurchRuleNotation as Notation
import CombinatoryIntrinsicRules as Index
import CombinatoryImageRules as Shape
import CombinatoryDataTree as Data
import NativeChurchTree as Tree
import NativeChurchTreeView as View
import NativeChurchRanks as Ranks
import NativeChurchViewRuleLowering as ViewMapping
import NativeChurchRuleMapping as Mapping
import NativeChurchPatterns as Pattern
import NativeChurchTreeConstructors as Node
import NativeTyping as N
import NativeAlgebra as A
import NativeSubstitution as Sub
import NativeConfluence as Confluence
import NativeLeibniz as L
import BoundedReduction as R
private variable m n k : Nat
private module Map = Mapping.Properties ViewMapping.mapping

right : Nat → N.Term n → N.Term n
right r t = View.right r (View.view r t)
right-typed : {Γ : N.Context n} {t : N.Term n} (r : Nat)
  → N.Typ Γ t (Tree.code-type (View.input-rank r))
  → N.Typ Γ (right r t) (Tree.code-type r)
right-typed r ht = View.right-typed r (View.view-typed r ht)
right-congruence : (r : Nat) {t u : N.Term n}
  → N.Beta t u → N.Beta (right r t) (right r u)
right-congruence r b = View.second-congruence (Tree.code-type r)
  (View.second-congruence (View.half r) (View.view-congruence r b))
right-replace : (σ : Fin m → N.Term n) (r : Nat) (t : N.Term m)
  → R.replace σ (right r t) ≡ right r (R.replace σ t)
right-replace σ r t = cong (View.right r) (View.replace σ r t)
right-pattern : (r : Nat) (σ : Fin k → N.Term n) (l t : Rule.Pattern k)
  → N.Beta (right r (Pattern.compile (View.input-rank r) σ (Rule.node l t)))
      (Pattern.compile r (λ i → View.lower r (σ i)) t)
right-pattern r σ l t = N.beta-trans
  (Confluence.steps-beta (View.right-node r
    (Pattern.compile (View.input-rank r) σ l) (Pattern.compile (View.input-rank r) σ t)))
  (Map.pattern-beta r σ t)

compact-right-typed : {Γ : N.Context n} {t : N.Term n} (r : Nat)
  → N.Typ Γ t (Tree.code-type (Ranks.raise6 r))
  → N.Typ Γ (right r t) (Tree.code-type r)
compact-right-typed {Γ = Γ} {t = t} r h = right-typed {Γ = Γ} {t = t} r
  (subst (λ a → N.Typ Γ t (Tree.code-type a)) (sym (Ranks.view r)) h)
compact-right-pattern : (r : Nat) (σ : Fin k → N.Term n) (l t : Rule.Pattern k)
  → N.Beta (right r (Pattern.compile (Ranks.raise6 r) σ (Rule.node l t)))
      (Pattern.compile r (λ i → View.lower r (σ i)) t)
compact-right-pattern r σ l t = subst
  (λ a → N.Beta (right r (Pattern.compile a σ (Rule.node l t)))
    (Pattern.compile r (λ i → View.lower r (σ i)) t)) (Ranks.view r) (right-pattern r σ l t)
compact-right-quoted : (r : Nat) (l t : Data.Tree)
  → N.Beta (right r (Tree.encode {n = n} (Ranks.raise6 r) (Data.node l t))) (Tree.encode r t)
compact-right-quoted {n = n} r l t = subst
  (λ a → N.Beta (right r (Tree.encode {n = n} a (Data.node l t))) (Tree.encode r t))
  (Ranks.view r) (View.right-encoded r l t)

level1 level2 input-rank : Nat → Nat
level1 r = Ranks.raise6 r
level2 r = Ranks.raise6 (level1 r)
input-rank r = Ranks.raise6 (level2 r)
project : Nat → N.Term n → N.Term n
project r J = right r (right (level1 r) (right (level2 r) J))
project-typed : {Γ : N.Context n} {J : N.Term n} (r : Nat)
  → N.Typ Γ J (Tree.code-type (input-rank r))
  → N.Typ Γ (project r J) (Tree.code-type r)
project-typed {Γ = Γ} {J = J} r h =
  compact-right-typed {Γ = Γ} {t = right (level1 r) (right (level2 r) J)} r
    (compact-right-typed {Γ = Γ} {t = right (level2 r) J} (level1 r)
      (compact-right-typed {Γ = Γ} {t = J} (level2 r) h))
project-replace : (σ : Fin m → N.Term n) (r : Nat) (J : N.Term m)
  → R.replace σ (project r J) ≡ project r (R.replace σ J)
project-replace σ r J = right-replace σ r (right (level1 r) (right (level2 r) J))
  ∙ cong (right r) (right-replace σ (level1 r) (right (level2 r) J)
    ∙ cong (right (level1 r)) (right-replace σ (level2 r) J))
program : Nat → N.Term n
program r = R.lam (Tree.code-type (input-rank r)) (project r (R.var fzero))
program-typed : (Γ : N.Context n) (r : Nat)
  → N.Typ Γ (program r) (L.arrow (Tree.code-type (input-rank r)) (Tree.code-type r))
program-typed Γ r = N.abstraction (Tree.code-sorted Γ (input-rank r))
  (project-typed {Γ = N.extend Γ (Tree.code-type (input-rank r))} {J = R.var fzero} r (N.lookup-var fzero))
program-rank : Nat → Nat
program-rank r = max (suc (Tree.code-rank (input-rank r))) (Tree.code-rank r)
program-sorted : (Γ : N.Context n) (r : Nat)
  → N.Typ Γ (L.arrow (Tree.code-type (input-rank r)) (Tree.code-type r)) (R.U (program-rank r))
program-sorted Γ r = L.arrow-sorted (Tree.code-sorted Γ (input-rank r)) (Tree.code-sorted Γ r)
private
  abstract
    close-beta : (A : N.Term n) (b : N.Term (suc n)) (x z : N.Term n)
      → R.substitute b x ≡ z → R.Steps (R.app (R.lam A b) x) z
    close-beta A b x z p = subst (R.Steps (R.app (R.lam A b) x)) p (R.next R.beta R.done)

program-beta : (r : Nat) (J : N.Term n)
  → R.Steps (R.app (program r) J) (project r J)
program-beta r J = close-beta (Tree.code-type (input-rank r)) (project r (R.var fzero)) J (project r J)
  (project-replace (R.single J) r (R.var fzero))

lower-fields : (r : Nat) → (Fin k → N.Term n) → Fin k → N.Term n
lower-fields r σ i = View.lower r (View.lower (level1 r) (View.lower (level2 r) (σ i)))

-- The four fields remain arbitrary native inhabitants, including open
-- constructor-method variables. No finite quotation hypothesis is used.
has-pattern : Nat → Rule.Pattern 4
has-pattern tag = Shape.tag tag (Index.fields4 Notation.v0 Notation.v1 Notation.v2 Notation.v3)
classifier-pattern : Rule.Pattern 4
classifier-pattern = Shape.fields2 Notation.v2 Notation.v3
constructor-beta : (tag r : Nat) (σ : Fin 4 → N.Term n)
  → N.Beta (project r (Pattern.compile (input-rank r) σ (has-pattern tag)))
      (Pattern.compile r (lower-fields r σ) classifier-pattern)
constructor-beta tag r σ = N.beta-trans
  (right-congruence r (right-congruence (level1 r)
    (compact-right-pattern (level2 r) σ (Rule.literal (Data.number tag))
      (Index.fields4 Notation.v0 Notation.v1 Notation.v2 Notation.v3))))
  (N.beta-trans
    (right-congruence r (compact-right-pattern (level1 r) (λ i → View.lower (level2 r) (σ i))
      Notation.v0 (Shape.fields3 Notation.v1 Notation.v2 Notation.v3)))
    (compact-right-pattern r (λ i → View.lower (level1 r) (View.lower (level2 r) (σ i)))
      Notation.v1 classifier-pattern))

quoted-beta : (tag r : Nat) (g t a D : Data.Tree)
  → N.Beta (project r (Tree.encode {n = n} (input-rank r) (Data.tag tag (Data.field4 g t a D))))
      (Tree.encode r (Data.field2 a D))
quoted-beta {n = n} tag r g t a D = N.beta-trans
  (right-congruence r (right-congruence (level1 r)
    (compact-right-quoted {n = n} (level2 r) (Data.number tag) (Data.field4 g t a D))))
  (N.beta-trans
    (right-congruence r (compact-right-quoted {n = n} (level1 r) g (Data.field3 t a D)))
    (compact-right-quoted {n = n} r t (Data.field2 a D)))
