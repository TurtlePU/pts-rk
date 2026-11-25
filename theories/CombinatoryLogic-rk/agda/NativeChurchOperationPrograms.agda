{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchOperationPrograms where

-- Actual closed native operation programs for a finite rule presentation.
-- All data and premise arguments may be arbitrary native inhabitants.
-- For delayed operation syntax these constructors ARE the operations; their
-- source interpretation/equivalence is a separate proof about the rule table.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import ChurchRuleSyntax as Rule
import CatalogueStages as St
import NativeChurchTree as Tree
import NativeChurchPatterns as Pattern
import NativeChurchRuleMethods as M
import NativeChurchProofFamily as Family
import NativeChurchRuleApplication as Apply
import NativeChurchRuleFold as Eliminate
import NativeChurchRuleConstructors as Constructor
import NativeChurchConstructorMethods as Closed
import NativeChurchIndexedClosure as Closure
import NativeChurchRuleNaturality as Natural
import NativeChurchProofNaturality as ProofNatural
import NativeChurchProofConversion as ProofConversion
import NativeChurchRuleLowering as Lower
import NativeChurchTreeLowering as TreeLower
import NativeArrowTelescope as Arrows
import NativeCatalogueTelescope as T
import NativeTelescopeFold as Fold
import NativeTyping as N
import NativeAlgebra as A
import NativeLeibniz as L
import BoundedReduction as R
private variable n m k v p q : Nat

parameters-replace : (σ : Fin m → N.Term n) (v : Nat) (f : N.Term m) (xs : Fin v → N.Term m)
  → R.replace σ (Apply.parameters v f xs)
    ≡ Apply.parameters v (R.replace σ f) (λ i → R.replace σ (xs i))
parameters-replace σ zero f xs = refl
parameters-replace σ (suc v) f xs = cong (λ t → R.app t (R.replace σ (xs fzero)))
  (parameters-replace σ v f (λ i → xs (fsuc i)))
premises-replace : (σ : Fin m → N.Term n) (p : Nat) (f : N.Term m) (xs : Fin p → N.Term m)
  → R.replace σ (Apply.premises p f xs)
    ≡ Apply.premises p (R.replace σ f) (λ i → R.replace σ (xs i))
premises-replace σ zero f xs = refl
premises-replace σ (suc p) f xs = premises-replace σ p (R.app f (xs fzero)) (λ i → xs (fsuc i))

filled-raise : {rs : St.Ranks k} (ts : T.Telescope m rs q)
  (σ : Fin m → N.Term n) (xs : Fin k → N.Term n) (i : Fin m)
  → Fold.filled ts σ xs (Arrows.raise k i) ≡ σ i
filled-raise (T.end Z) σ xs i = refl
filled-raise (T.bind A ts) σ xs i = filled-raise ts (T.plug σ (xs fzero)) (λ j → xs (fsuc j)) (fsuc i)
filled-parameter : (k : Nat) (rs : Fin k → Nat) (As : Fin k → N.Term m) (Z : N.Term m)
  (σ : Fin m → N.Term n) (xs : Fin k → N.Term n) (i : Fin k)
  → Fold.filled (Arrows.telescope {q = q} k rs As Z) σ xs (Arrows.parameter k i) ≡ xs i
filled-parameter zero rs As Z σ xs ()
filled-parameter {q = q} (suc k) rs As Z σ xs i = St.fin-cases
  (λ i → Fold.filled (Arrows.telescope {q = q} (suc k) rs As Z) σ xs (Arrows.parameter (suc k) i) ≡ xs i) i
  (filled-raise (Arrows.telescope {q = q} k (λ j → rs (fsuc j)) (λ j → R.shift (As (fsuc j))) (R.shift Z))
    (T.plug σ (xs fzero)) (λ j → xs (fsuc j)) fzero)
  (λ j → filled-parameter k (λ z → rs (fsuc z)) (λ z → R.shift (As (fsuc z))) (R.shift Z)
    (T.plug σ (xs fzero)) (λ z → xs (fsuc z)) j)

-- The external tuple merely supplies arguments to an ACTUAL native lambda.
-- This simultaneous filling is the exact reduction result, not a proof-side
-- replacement for the running program.
parameter-fill : (v : Nat) → (Fin m → N.Term n) → (Fin v → N.Term n)
  → Fin (M.scope v m) → N.Term n
parameter-fill zero σ xs = σ
parameter-fill (suc v) σ xs = T.plug (parameter-fill v σ (λ i → xs (fsuc i))) (xs fzero)

parameters-beta : (r v : Nat) (b : N.Term (M.scope v m))
  (σ : Fin m → N.Term n) (xs : Fin v → N.Term n)
  → R.Steps (Apply.parameters v (R.replace σ (Closed.abstract-parameters r v b)) xs)
      (R.replace (parameter-fill v σ xs) b)
parameters-beta r zero b σ xs = R.done
parameters-beta r (suc v) b σ xs = R.steps-trans
  (R.steps-app (parameters-beta r v (R.lam (Tree.code-type r) b) σ (λ i → xs (fsuc i))) R.done)
  (subst (R.Steps _) (Apply.fill-step (parameter-fill v σ (λ i → xs (fsuc i))) (xs fzero) b)
    (R.next R.beta R.done))

premises-steps : (p : Nat) (xs : Fin p → N.Term n) {f g : N.Term n}
  → R.Steps f g → R.Steps (Apply.premises p f xs) (Apply.premises p g xs)
premises-steps zero xs step = step
premises-steps (suc p) xs step = premises-steps p (λ i → xs (fsuc i)) (R.steps-app step R.done)

premises-run : (p : Nat) (f : N.Term n) (xs : Fin p → N.Term n)
  → Apply.premises p f xs ≡ T.run-tuple p f xs
premises-run zero f xs = refl
premises-run (suc p) f xs = premises-run p (R.app f (xs fzero)) (λ i → xs (fsuc i))

module Table (r q : Nat) (rules : Fin k → Rule.Rule) where
  program : Fin k → N.Term n
  program i = Closed.Construction.construct r q rules i
  program-typed : (Γ : N.Context n) (i : Fin k)
    → N.Typ Γ (program i) (Family.constructor-type r q rules (rules i))
  program-typed Γ i = Closed.Construction.typed-constructor r q rules i Γ

  apply : (i : Fin k) → (Fin (Rule.variables (rules i)) → N.Term n)
    → (Fin (Rule.premises (rules i)) → N.Term n) → N.Term n
  apply i xs ps = Apply.premises (Rule.premises (rules i))
    (Apply.parameters (Rule.variables (rules i)) (program i) xs) ps

  apply-typed : {Γ : N.Context n} (i : Fin k)
    (xs : Fin (Rule.variables (rules i)) → N.Term n)
    (ps : Fin (Rule.premises (rules i)) → N.Term n)
    → ((j : Fin (Rule.variables (rules i))) → N.Typ Γ (xs j) (Tree.code-type r))
    → ((j : Fin (Rule.premises (rules i))) → N.Typ Γ (ps j)
      (M.proof-type r q rules (Pattern.compile r xs (Rule.premise (rules i) j))))
    → N.Typ Γ (apply i xs ps)
      (M.proof-type r q rules (Pattern.compile r xs (Rule.conclusion (rules i))))
  apply-typed {Γ = Γ} i xs ps hx hp = N.conversion
    (Apply.premises-typed (Rule.premises (rules i))
      (λ j → R.app (Family.family r q rules) (Pattern.compile r xs (Rule.premise (rules i) j))) ps
      (Apply.method-applied r (rules i) xs (Closed.Construction.typed r q rules i Γ) hx)
      (λ j → N.conversion (hp j)
        (L.arrow-apply (Family.family-typed Γ r q rules) (Pattern.typed r xs hx (Rule.premise (rules i) j)))
        (N.beta-sym (Family.family-beta r q rules (Pattern.compile r xs (Rule.premise (rules i) j))))))
    (M.proof-sorted r q rules (Pattern.typed r xs hx (Rule.conclusion (rules i))))
    (Family.family-beta r q rules (Pattern.compile r xs (Rule.conclusion (rules i))))

  program-rank : Fin k → Nat
  program-rank i = M.method-rank r (M.proof-rank r q rules) (rules i)
  program-sorted : (Γ : N.Context n) (i : Fin k)
    → N.Typ Γ (Family.constructor-type r q rules (rules i)) (R.U (program-rank i))
  program-sorted Γ i = M.quantify-sorted r (Rule.variables (rules i))
    (M.arrows-sorted (Rule.premises (rules i))
      (λ j → M.proof-type r q rules (Pattern.compile r (λ z → R.var (M.slot z)) (Rule.premise (rules i) j)))
      (λ _ → M.proof-rank r q rules)
      (λ j → M.proof-sorted r q rules (Pattern.typed r _ (M.slot-typed Γ r (Rule.variables (rules i))) (Rule.premise (rules i) j)))
      (M.proof-sorted r q rules (Pattern.typed r _ (M.slot-typed Γ r (Rule.variables (rules i))) (Rule.conclusion (rules i)))))

  -- Reuse one checked constructor at its public schema through a proved
  -- finite-table lookup equality. No operation-specific typing proof repeats.
  module Selected (schema : Rule.Rule) (i : Fin k) (agrees : rules i ≡ schema) where
    closed : N.Term n
    closed = program i
    closed-type : N.Term n
    closed-type = Family.constructor-type r q rules schema
    closed-rank : Nat
    closed-rank = M.method-rank r (M.proof-rank r q rules) schema
    closed-typed : (Γ : N.Context n) → N.Typ Γ closed closed-type
    closed-typed Γ = subst (λ rule → N.Typ Γ closed (Family.constructor-type r q rules rule))
      agrees (program-typed Γ i)
    closed-sorted : (Γ : N.Context n) → N.Typ Γ closed-type (R.U closed-rank)
    closed-sorted Γ = subst (λ rule → N.Typ Γ (Family.constructor-type r q rules rule)
      (R.U (M.method-rank r (M.proof-rank r q rules) rule))) agrees (program-sorted Γ i)
    method-typed : (Γ : N.Context n)
      → N.Typ Γ closed (M.method r schema (Family.family r q rules))
    method-typed Γ = N.conversion (closed-typed Γ)
      (M.method-sorted r (M.proof-rank r q rules) schema (Family.family-typed Γ r q rules))
      (N.beta-sym (Family.method-beta r q rules schema))
    invoke : (Fin (Rule.variables schema) → N.Term n)
      → (Fin (Rule.premises schema) → N.Term n) → N.Term n
    invoke xs ps = Apply.premises (Rule.premises schema)
      (Apply.parameters (Rule.variables schema) closed xs) ps
    typed : {Γ : N.Context n} (xs : Fin (Rule.variables schema) → N.Term n)
      (ps : Fin (Rule.premises schema) → N.Term n)
      → (∀ j → N.Typ Γ (xs j) (Tree.code-type r))
      → (∀ j → N.Typ Γ (ps j) (M.proof-type r q rules (Pattern.compile r xs (Rule.premise schema j))))
      → N.Typ Γ (invoke xs ps) (M.proof-type r q rules (Pattern.compile r xs (Rule.conclusion schema)))
    typed {Γ = Γ} xs ps hx hp = N.conversion
      (Apply.premises-typed (Rule.premises schema)
        (λ j → R.app (Family.family r q rules) (Pattern.compile r xs (Rule.premise schema j))) ps
        (Apply.method-applied r schema xs (method-typed Γ) hx)
        (λ j → N.conversion (hp j)
          (L.arrow-apply (Family.family-typed Γ r q rules) (Pattern.typed r xs hx (Rule.premise schema j)))
          (N.beta-sym (Family.family-beta r q rules (Pattern.compile r xs (Rule.premise schema j))))))
      (M.proof-sorted r q rules (Pattern.typed r xs hx (Rule.conclusion schema)))
      (Family.family-beta r q rules (Pattern.compile r xs (Rule.conclusion schema)))

  module Running (i : Fin k) (σ : Fin m → N.Term n)
    (xs : Fin (Rule.variables (rules i)) → N.Term n)
    (ps : Fin (Rule.premises (rules i)) → N.Term n) where
    private module C = Closed.Construction r q rules i
    result : N.Term n
    result = R.replace (Fold.filled C.telescope (parameter-fill (Rule.variables (rules i)) σ xs) ps) C.body
    beta : R.Steps
      (Apply.premises (Rule.premises (rules i))
        (Apply.parameters (Rule.variables (rules i)) (R.replace σ (program i)) xs) ps) result
    beta = R.steps-trans
      (premises-steps (Rule.premises (rules i)) ps
        (parameters-beta r (Rule.variables (rules i)) (Fold.close C.telescope C.body) σ xs))
      (subst (λ z → R.Steps z result)
        (sym (premises-run (Rule.premises (rules i))
          (R.replace (parameter-fill (Rule.variables (rules i)) σ xs) (Fold.close C.telescope C.body)) ps))
        (Fold.fold-beta C.telescope C.body (parameter-fill (Rule.variables (rules i)) σ xs) ps))

  apply-result : (i : Fin k) → (Fin (Rule.variables (rules i)) → N.Term n)
    → (Fin (Rule.premises (rules i)) → N.Term n) → N.Term n
  apply-result i xs ps = Running.result i R.var xs ps
  apply-beta : (i : Fin k) (xs : Fin (Rule.variables (rules i)) → N.Term n)
    (ps : Fin (Rule.premises (rules i)) → N.Term n)
    → R.Steps (apply i xs ps) (apply-result i xs ps)
  apply-beta i xs ps = subst
    (λ f → R.Steps (Apply.premises (Rule.premises (rules i))
      (Apply.parameters (Rule.variables (rules i)) f xs) ps) (apply-result i xs ps))
    (A.replace-id (program i)) (Running.beta i R.var xs ps)

  -- Recoding is homomorphic for the COMPLETE finite operation table; it
  -- applies to arbitrary native proof inhabitants, not only quoted proofs.
  recode : N.Term n
  recode = Lower.program r q rules
  recode-typed : (Γ : N.Context n)
    → N.Typ Γ recode (Lower.program-type r q rules)
  recode-typed Γ = Lower.program-typed Γ r q rules
  recode-apply : N.Term n → N.Term n → N.Term n
  recode-apply = Lower.apply r q rules
  recode-applied : (Γ : N.Context n) (J f : N.Term n)
    → N.Typ Γ J (Tree.code-type (TreeLower.input-rank r))
    → N.Typ Γ f (M.proof-type (TreeLower.input-rank r) q rules J)
    → N.Typ Γ (recode-apply J f) (M.proof-type r q rules (TreeLower.lower r J))
  recode-applied Γ J f = Lower.apply-typed Γ r q rules J f

  recode-pattern : (Γ : N.Context n) (pat : Rule.Pattern v)
    (xs : Fin v → N.Term n) (f : N.Term n)
    → ((j : Fin v) → N.Typ Γ (xs j) (Tree.code-type (TreeLower.input-rank r)))
    → N.Typ Γ f (M.proof-type (TreeLower.input-rank r) q rules
        (Pattern.compile (TreeLower.input-rank r) xs pat))
    → N.Typ Γ (recode-apply (Pattern.compile (TreeLower.input-rank r) xs pat) f)
        (M.proof-type r q rules (Pattern.compile r (λ j → TreeLower.lower r (xs j)) pat))
  recode-pattern Γ pat xs f hx hf = N.conversion
    (recode-applied Γ (Pattern.compile (TreeLower.input-rank r) xs pat) f
      (Pattern.typed (TreeLower.input-rank r) xs hx pat) hf)
    (M.proof-sorted r q rules (Pattern.typed r (λ j → TreeLower.lower r (xs j))
      (λ j → TreeLower.lower-typed r (hx j)) pat))
    (ProofConversion.index-beta r q rules (TreeLower.pattern-beta r xs pat))

  module Constructed (i : Fin k)
    (xs : Fin (Rule.variables (rules i)) → N.Term m)
    (ps : Fin (Rule.premises (rules i)) → N.Term m) where
    module K = Constructor.Constructor r q rules i xs ps
    module C = Closure.Construction r q rules K.index
    module Filling (σ : Fin m → N.Term n) (P : N.Term n) (hs : Fin k → N.Term n) where
      arguments : Fin (suc k) → N.Term n
      arguments i = R.caseFin i P hs
      filled = Fold.filled C.telescope σ arguments
      lift : (t : N.Term m) → R.replace filled (C.lift t) ≡ R.replace σ t
      lift t = A.replace-rename (Arrows.raise k) filled (R.shift t)
        ∙ A.replace-rename fsuc (λ j → filled (Arrows.raise k j)) t
        ∙ A.replace-cong _ σ (λ j → filled-raise C.methods (T.plug σ P) hs (fsuc j)) t
      predicate : R.replace filled C.predicate ≡ P
      predicate = filled-raise C.methods (T.plug σ P) hs fzero
      handler : (j : Fin k) → R.replace filled (C.handlers j) ≡ hs j
      handler j = filled-parameter k C.ranks C.types C.result (T.plug σ P) hs j
      premise-value : (j : Fin (Rule.premises (rules i)))
        → R.replace filled (K.premise-values j)
          ≡ Eliminate.fold k (R.replace σ (ps j)) P hs
      premise-value j = premises-replace filled k (R.app (C.lift (ps j)) C.predicate) C.handlers
        ∙ cong₂ (Apply.premises k) (cong₂ R.app (lift (ps j)) predicate) (funExt handler)
      body : R.replace filled K.body
        ≡ Apply.premises (Rule.premises (rules i))
            (Apply.parameters (Rule.variables (rules i)) (hs i) (λ j → R.replace σ (xs j)))
            (λ j → Eliminate.fold k (R.replace σ (ps j)) P hs)
      body = premises-replace filled (Rule.premises (rules i))
        (Apply.parameters (Rule.variables (rules i)) (C.handlers i) K.parameters) K.premise-values
        ∙ cong₂ (Apply.premises (Rule.premises (rules i)))
          (parameters-replace filled (Rule.variables (rules i)) (C.handlers i) K.parameters
            ∙ cong₂ (Apply.parameters (Rule.variables (rules i))) (handler i) (funExt (λ j → lift (xs j))))
          (funExt premise-value)

    private
      run : (k : Nat) (f : N.Term n) (xs : Fin k → N.Term n)
        → Apply.premises k f xs ≡ T.run-tuple k f xs
      run zero f xs = refl
      run (suc k) f xs = run k (R.app f (xs fzero)) (λ i → xs (fsuc i))
    eliminate-beta : (σ : Fin m → N.Term n) (P : N.Term n) (hs : Fin k → N.Term n)
      → R.Steps (Eliminate.fold k (R.replace σ K.construct) P hs)
          (Apply.premises (Rule.premises (rules i))
            (Apply.parameters (Rule.variables (rules i)) (hs i) (λ j → R.replace σ (xs j)))
            (λ j → Eliminate.fold k (R.replace σ (ps j)) P hs))
    eliminate-beta σ P hs = subst (λ endpoints → R.Steps (fst endpoints) (snd endpoints))
      (λ j → sym (run k (R.app (R.replace σ K.construct) P) hs) j , Filling.body σ P hs j)
      (Fold.fold-beta C.telescope K.body σ (λ j → R.caseFin j P hs))
