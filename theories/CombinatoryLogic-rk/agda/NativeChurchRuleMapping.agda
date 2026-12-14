{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchRuleMapping where

-- Fuse a native indexed Church proof with a lowered data predicate.
-- Every input certificate may be an arbitrary native inhabitant.  No
-- external derivation compiler, source readout, parametricity, or no-junk
-- hypothesis participates in the executable term.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import ChurchRuleSyntax as Rule
import NativeChurchTree as Tree
import NativeChurchPatterns as Pattern
import NativeChurchRuleMethods as M
import NativeChurchRuleNaturality as Natural
import NativeChurchRuleApplication as Apply
import NativeChurchConstructorMethods as Constructors
import NativeChurchIndexedClosure as Closure
import NativeChurchRuleFold as Fold
import NativeChurchProofNaturality as ProofNatural
import NativeArrowTelescope as Arrows
import NativeTelescopeFold
import NativeTyping as N
import NativeSubstitution as Sub
import NativeAlgebra as Algebra
import NativeConfluence as Confluence
import NativeInversion as Inversion
import NativeLeibniz as L
import BoundedReduction as R

import NativeChurchTreeConstructors as Node
import NativeChurchTreeNaturality as TreeNatural
import CombinatoryDataTree as Data

-- Ordinary native program algebra, with TWO concrete instances below the
-- generic proof: the compact re-encoder and the four-field head view.
-- The program/application field prevents an external tree transformer from
-- masquerading as an internal native computation.
record TreeMap : Set where
  field
    input-rank : Nat → Nat
    lower : {n : Nat} → Nat → N.Term n → N.Term n
    lower-typed : {n : Nat} {Γ : N.Context n} {t : N.Term n} (r : Nat)
      → N.Typ Γ t (Tree.code-type (input-rank r)) → N.Typ Γ (lower r t) (Tree.code-type r)
    replace : {m n : Nat} (σ : Fin m → N.Term n) (r : Nat) (t : N.Term m)
      → R.replace σ (lower r t) ≡ lower r (R.replace σ t)
    rename : {m n : Nat} (ρ : Fin m → Fin n) (r : Nat) (t : N.Term m)
      → R.rename ρ (lower r t) ≡ lower r (R.rename ρ t)
    congruence : {n : Nat} (r : Nat) {t u : N.Term n}
      → N.Beta t u → N.Beta (lower r t) (lower r u)
    leaf-beta : {n : Nat} (r : Nat)
      → R.Steps (lower r (Tree.encode {n = n} (input-rank r) Data.leaf)) (Tree.encode r Data.leaf)
    node-beta : {n : Nat} (r : Nat) (l t : N.Term n)
      → R.Steps (lower r (Node.node (input-rank r) l t)) (Node.node r (lower r l) (lower r t))
    program : {n : Nat} → Nat → N.Term n
    program-typed : {n : Nat} (Γ : N.Context n) (r : Nat)
      → N.Typ Γ (program r) (L.arrow (Tree.code-type (input-rank r)) (Tree.code-type r))
    program-beta : {n : Nat} (r : Nat) (t : N.Term n)
      → R.Steps (R.app (program r) t) (lower r t)

module Properties (mapping : TreeMap) where
  open TreeMap mapping public
  private variable n k : Nat
  pattern-beta : (r : Nat) (σ : Fin k → N.Term n) (p : Rule.Pattern k)
    → N.Beta (lower r (Pattern.compile (input-rank r) σ p))
        (Pattern.compile r (λ i → lower r (σ i)) p)
  pattern-beta r σ (Rule.free i) = N.beta-refl
  pattern-beta r σ Rule.leaf = Confluence.steps-beta (leaf-beta r)
  pattern-beta r σ (Rule.node l t) = N.beta-trans
    (Confluence.steps-beta (node-beta r (Pattern.compile (input-rank r) σ l) (Pattern.compile (input-rank r) σ t)))
    (TreeNatural.node-beta r (pattern-beta r σ l) (pattern-beta r σ t))
  encoded-beta : (r : Nat) (t : Data.Tree)
    → N.Beta (lower r (Tree.encode {n = n} (input-rank r) t)) (Tree.encode r t)
  encoded-beta r Data.leaf = Confluence.steps-beta (leaf-beta r)
  encoded-beta r (Data.node l t) = N.beta-trans
    (congruence r (N.beta-sym (Confluence.steps-beta (TreeNatural.node-encoded-beta (input-rank r) l t))))
    (N.beta-trans (Confluence.steps-beta (node-beta r (Tree.encode (input-rank r) l) (Tree.encode (input-rank r) t)))
      (N.beta-trans (TreeNatural.node-beta r (encoded-beta r l) (encoded-beta r t))
        (Confluence.steps-beta (TreeNatural.node-encoded-beta r l t))))

module With (mapping : TreeMap) where
  private module Lower = Properties mapping
  private variable n m k : Nat

  pull : Nat → N.Term n → N.Term n
  pull r P = R.lam (Tree.code-type (Lower.input-rank r))
    (R.app (R.shift P) (Lower.lower r (R.var fzero)))
  pull-typed : {Γ : N.Context n} {P : N.Term n} (r q : Nat)
    → N.Typ Γ P (M.predicate r q) → N.Typ Γ (pull r P) (M.predicate (Lower.input-rank r) q)
  pull-typed {Γ = Γ} r q hP = N.abstraction (Tree.code-sorted Γ (Lower.input-rank r))
    (L.arrow-apply (Sub.weakening hP) (Lower.lower-typed r (N.lookup-var fzero)))
  pull-beta : (r : Nat) (P x : N.Term n)
    → N.Beta (R.app (pull r P) x) (R.app P (Lower.lower r x))
  pull-beta r P x = N.beta-trans (N.beta-step R.beta)
    (Inversion.beta-path (cong₂ R.app (Algebra.substitute-shift P x)
      (Lower.replace (R.single x) r (R.var fzero))))
  pull-rename : (ρ : Fin m → Fin n) (r : Nat) (P : N.Term m)
    → R.rename ρ (pull r P) ≡ pull r (R.rename ρ P)
  pull-rename ρ r P = cong (R.lam (Tree.code-type (Lower.input-rank r)))
    (cong₂ R.app (Algebra.rename-shift ρ P)
      (Lower.rename (R.liftRenaming ρ) r (R.var fzero)))
  pull-shift : (v r : Nat) (P : N.Term n)
    → M.shift v (pull r P) ≡ pull r (M.shift v P)
  pull-shift zero r P = refl
  pull-shift (suc v) r P = cong R.shift (pull-shift v r P) ∙ pull-rename fsuc r (M.shift v P)

  weaken-method : {Γ : N.Context n} {P H : N.Term n} (s v r : Nat) (schema : Rule.Rule)
    → N.Typ Γ H (M.method r schema P)
    → N.Typ (M.context s v Γ) (M.shift v H) (M.method r schema (M.shift v P))
  weaken-method s zero r schema h = h
  weaken-method {Γ = Γ} {P} {H} s (suc v) r schema h = subst
    (N.Typ (M.context s (suc v) Γ) (M.shift (suc v) H))
    (Natural.method fsuc r schema (M.shift v P)) (Sub.weakening (weaken-method s v r schema h))
  weaken-predicate : {Γ : N.Context n} {P : N.Term n} (s v r q : Nat)
    → N.Typ Γ P (M.predicate r q)
    → N.Typ (M.context s v Γ) (M.shift v P) (M.predicate r q)
  weaken-predicate s zero r q h = h
  weaken-predicate s (suc v) r q h = Sub.weakening (weaken-predicate s v r q h)

  arrows-beta : (p : Nat) (A B : Fin p → N.Term n) {X Y : N.Term n}
    → ((i : Fin p) → N.Beta (A i) (B i)) → N.Beta X Y
    → N.Beta (M.arrows p A X) (M.arrows p B Y)
  arrows-beta zero A B hs h = h
  arrows-beta (suc p) A B hs h = Algebra.beta-pi (hs fzero)
    (Algebra.beta-rename fsuc (arrows-beta p (λ i → A (fsuc i)) (λ i → B (fsuc i)) (λ i → hs (fsuc i)) h))

  module Handler {n : Nat} (r q : Nat) (schema : Rule.Rule) (P H : N.Term n) where
    v p : Nat
    v = Rule.variables schema
    p = Rule.premises schema
    Rr = Lower.input-rank r
    variables : Fin v → N.Term (M.scope v n)
    variables i = R.var (M.slot i)
    lowered : Fin v → N.Term (M.scope v n)
    lowered i = Lower.lower r (variables i)
    body : N.Term (M.scope v n)
    body = Apply.parameters v (M.shift v H) lowered
    construct : N.Term n
    construct = Constructors.abstract-parameters Rr v body

    assertion-beta : (pat : Rule.Pattern v)
      → N.Beta (M.assertion Rr v (pull r P) pat)
        (R.app (M.shift v P) (Pattern.compile r lowered pat))
    assertion-beta pat = N.beta-trans
      (Inversion.beta-path (cong (λ Q → R.app Q (Pattern.compile Rr variables pat)) (pull-shift v r P)))
      (N.beta-trans (pull-beta r (M.shift v P) (Pattern.compile Rr variables pat))
        (Algebra.beta-app N.beta-refl (Lower.pattern-beta r variables pat)))

    body-type : N.Term (M.scope v n)
    body-type = M.arrows p (λ i → M.assertion Rr v (pull r P) (Rule.premise schema i))
      (M.assertion Rr v (pull r P) (Rule.conclusion schema))
    body-typed : (Γ : N.Context n) → N.Typ Γ P (M.predicate r q)
      → N.Typ Γ H (M.method r schema P) → N.Typ (M.context Rr v Γ) body body-type
    body-typed Γ hP hH = N.conversion
      (Apply.method-applied r schema lowered (weaken-method Rr v r schema hH)
        (λ i → Lower.lower-typed r (M.slot-typed Γ Rr v i)))
      (M.arrows-sorted p (λ i → M.assertion Rr v (pull r P) (Rule.premise schema i)) (λ _ → q)
        (λ i → M.assertion-sorted Rr q v (pull-typed r q hP) (Rule.premise schema i))
        (M.assertion-sorted Rr q v (pull-typed r q hP) (Rule.conclusion schema)))
      (N.beta-sym (arrows-beta p
        (λ i → M.assertion Rr v (pull r P) (Rule.premise schema i))
        (λ i → R.app (M.shift v P) (Pattern.compile r lowered (Rule.premise schema i)))
        (λ i → assertion-beta (Rule.premise schema i)) (assertion-beta (Rule.conclusion schema))))
    typed : (Γ : N.Context n) → N.Typ Γ P (M.predicate r q)
      → N.Typ Γ H (M.method r schema P) → N.Typ Γ construct (M.method Rr schema (pull r P))
    typed Γ hP hH = Constructors.abstract-typed Rr v (body-typed Γ hP hH)

  module Transform {n k : Nat} (r q : Nat) (rules : Fin k → Rule.Rule) (J f : N.Term n) where
    Rr = Lower.input-rank r
    module Out = Closure.Construction r q rules (Lower.lower r J)
    predicate : N.Term (NativeTelescopeFold.scope k (suc n))
    predicate = pull r Out.predicate
    methods : Fin k → N.Term (NativeTelescopeFold.scope k (suc n))
    methods i = Handler.construct r q (rules i) Out.predicate (Out.handlers i)
    body : N.Term (NativeTelescopeFold.scope k (suc n))
    body = Fold.fold k (Out.lift f) predicate methods
    transform : N.Term n
    transform = Out.close body

    type-lift : Out.lift (M.proof-type Rr q rules J)
      ≡ M.proof-type Rr q rules (Out.lift J)
    type-lift = cong (R.rename (Arrows.raise k)) (ProofNatural.rename fsuc Rr q rules J)
      ∙ ProofNatural.rename (Arrows.raise k) Rr q rules (R.shift J)
    index-lift : Out.lift (Lower.lower r J) ≡ Lower.lower r (Out.lift J)
    index-lift = cong (R.rename (Arrows.raise k)) (Lower.rename fsuc r J)
      ∙ Lower.rename (Arrows.raise k) r (R.shift J)
    body-typed : (Γ : N.Context n) → N.Typ Γ J (Tree.code-type Rr)
      → N.Typ Γ f (M.proof-type Rr q rules J)
      → N.Typ (Out.context Γ) body (R.app Out.predicate (Out.lift (Lower.lower r J)))
    body-typed Γ hJ hf = N.conversion
      (Fold.typed {Γ = Out.context Γ} {f = Out.lift f} {P = predicate} {J = Out.lift J} Rr q rules methods
        (subst (N.Typ (Out.context Γ) (Out.lift f)) type-lift (Out.lift-typed hf))
        (pull-typed r q (Out.predicate-typed Γ))
        (λ i → Handler.typed r q (rules i) Out.predicate (Out.handlers i) (Out.context Γ)
          (Out.predicate-typed Γ) (Out.handlers-typed Γ i)))
      (L.arrow-apply (Out.predicate-typed Γ) (Out.lift-typed (Lower.lower-typed r hJ)))
      (N.beta-trans (pull-beta r Out.predicate (Out.lift J))
        (Inversion.beta-path (cong (R.app Out.predicate) (sym index-lift))))
    typed : (Γ : N.Context n) → N.Typ Γ J (Tree.code-type Rr)
      → N.Typ Γ f (M.proof-type Rr q rules J)
      → N.Typ Γ transform (M.proof-type r q rules (Lower.lower r J))
    typed Γ hJ hf = Out.close-typed (Lower.lower-typed r hJ) (body-typed Γ hJ hf)

  program : (r q : Nat) → (Fin k → Rule.Rule) → N.Term n
  program r q rules = R.lam (Tree.code-type (Lower.input-rank r))
    (R.lam (M.proof-type (Lower.input-rank r) q rules (R.var fzero))
      (Transform.transform r q rules (R.var (fsuc fzero)) (R.var fzero)))
  program-type : (r q : Nat) → (Fin k → Rule.Rule) → N.Term n
  program-type r q rules = R.pi (Tree.code-type (Lower.input-rank r))
    (R.pi (M.proof-type (Lower.input-rank r) q rules (R.var fzero))
      (M.proof-type r q rules (Lower.lower r (R.var (fsuc fzero)))))
  program-typed : (Γ : N.Context n) (r q : Nat) (rules : Fin k → Rule.Rule)
    → N.Typ Γ (program r q rules) (program-type r q rules)
  program-typed Γ r q rules = N.abstraction (Tree.code-sorted Γ (Lower.input-rank r))
    (N.abstraction (M.proof-sorted (Lower.input-rank r) q rules (N.lookup-var fzero))
      (Transform.typed r q rules (R.var (fsuc fzero)) (R.var fzero) _
        (N.lookup-var (fsuc fzero))
        (subst (N.Typ _ (R.var fzero))
          (ProofNatural.rename fsuc (Lower.input-rank r) q rules (R.var fzero)) (N.lookup-var fzero))))

  apply : (r q : Nat) → (Fin k → Rule.Rule) → N.Term n → N.Term n → N.Term n
  apply r q rules J f = R.app (R.app (program r q rules) J) f
  apply-typed : (Γ : N.Context n) (r q : Nat) (rules : Fin k → Rule.Rule) (J f : N.Term n)
    → N.Typ Γ J (Tree.code-type (Lower.input-rank r))
    → N.Typ Γ f (M.proof-type (Lower.input-rank r) q rules J)
    → N.Typ Γ (apply r q rules J f) (M.proof-type r q rules (Lower.lower r J))
  apply-typed Γ r q rules J f hJ hf = subst (N.Typ Γ (apply r q rules J f)) second
    (N.application (subst (N.Typ Γ (R.app (program r q rules) J)) first
      (N.application (program-typed Γ r q rules) hJ)) hf)
    where
    Rr = Lower.input-rank r
    first : R.substitute
      (R.pi (M.proof-type Rr q rules (R.var fzero))
        (M.proof-type r q rules (Lower.lower r (R.var (fsuc fzero))))) J
      ≡ R.pi (M.proof-type Rr q rules J) (M.proof-type r q rules (Lower.lower r (R.shift J)))
    first = cong₂ R.pi (ProofNatural.replace (R.single J) Rr q rules (R.var fzero))
      (ProofNatural.replace (R.liftSubstitution (R.single J)) r q rules (Lower.lower r (R.var (fsuc fzero)))
        ∙ cong (M.proof-type r q rules)
          (Lower.replace (R.liftSubstitution (R.single J)) r (R.var (fsuc fzero))))
    second : R.substitute (M.proof-type r q rules (Lower.lower r (R.shift J))) f
      ≡ M.proof-type r q rules (Lower.lower r J)
    second = ProofNatural.replace (R.single f) r q rules (Lower.lower r (R.shift J))
      ∙ cong (M.proof-type r q rules)
        (Lower.replace (R.single f) r (R.shift J) ∙ cong (Lower.lower r) (Algebra.substitute-shift J f))

  import NativeCatalogueTelescope as Telescope

  private
    run-premises : (k : Nat) (f : N.Term n) (xs : Fin k → N.Term n)
      → Apply.premises k f xs ≡ Telescope.run-tuple k f xs
    run-premises zero f xs = refl
    run-premises (suc k) f xs = run-premises k (R.app f (xs fzero)) (λ i → xs (fsuc i))
    arguments : N.Term n → (Fin k → N.Term n) → Fin (suc k) → N.Term n
    arguments P methods i = R.caseFin i P methods

  -- Literal constructor computation of the fused handler.  The input f is
  -- arbitrary; the result is the actual original filled handler body.
  result : (r q : Nat) (rules : Fin k → Rule.Rule) (J f : N.Term m)
    (σ : Fin m → N.Term n) (P : N.Term n) (methods : Fin k → N.Term n) → N.Term n
  result r q rules J f σ P methods = R.replace
    (NativeTelescopeFold.filled (Transform.Out.telescope r q rules J f) σ (arguments P methods))
    (Transform.body r q rules J f)
  eliminate-beta : (r q : Nat) (rules : Fin k → Rule.Rule) (J f : N.Term m)
    (σ : Fin m → N.Term n) (P : N.Term n) (methods : Fin k → N.Term n)
    → R.Steps (Fold.fold k (R.replace σ (Transform.transform r q rules J f)) P methods)
        (result r q rules J f σ P methods)
  eliminate-beta {k = k} r q rules J f σ P methods = subst
    (λ t → R.Steps t (result r q rules J f σ P methods))
    (sym (run-premises k (R.app (R.replace σ (Transform.transform r q rules J f)) P) methods))
    (NativeTelescopeFold.fold-beta (Transform.Out.telescope r q rules J f)
      (Transform.body r q rules J f) σ (arguments P methods))

  program-rank : (r q : Nat) → (Fin k → Rule.Rule) → Nat
  program-rank r q rules = max (suc (Tree.code-rank (Lower.input-rank r)))
    (max (suc (M.proof-rank (Lower.input-rank r) q rules)) (M.proof-rank r q rules))
  program-sorted : (Γ : N.Context n) (r q : Nat) (rules : Fin k → Rule.Rule)
    → N.Typ Γ (program-type r q rules) (R.U (program-rank r q rules))
  program-sorted Γ r q rules = N.product (Tree.code-sorted Γ (Lower.input-rank r))
    (N.product (M.proof-sorted (Lower.input-rank r) q rules (N.lookup-var fzero))
      (M.proof-sorted r q rules (Lower.lower-typed r (N.lookup-var (fsuc fzero)))))

  import NativeChurchProofConversion as Conversion

  -- On quoted data, the result belongs to the EXACT same finite judgment
  -- at the requested lower carrier rank. The proof inhabitant remains arbitrary.
  quoted-typed : (Γ : N.Context n) (r q : Nat) (rules : Fin k → Rule.Rule)
    (J : Data.Tree) (f : N.Term n)
    → N.Typ Γ f (M.proof-type (Lower.input-rank r) q rules (Tree.encode (Lower.input-rank r) J))
    → N.Typ Γ (apply r q rules (Tree.encode (Lower.input-rank r) J) f)
        (M.proof-type r q rules (Tree.encode r J))
  quoted-typed Γ r q rules J f hf = N.conversion
    (apply-typed Γ r q rules (Tree.encode (Lower.input-rank r) J) f
      (Tree.encode-typed Γ (Lower.input-rank r) J) hf)
    (M.proof-sorted r q rules (Tree.encode-typed Γ r J))
    (Conversion.index-beta r q rules (Lower.encoded-beta r J))
