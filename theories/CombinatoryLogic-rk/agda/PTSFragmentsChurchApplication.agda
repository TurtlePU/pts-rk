{-# OPTIONS --cubical --safe --guardedness #-}
module PTSFragmentsChurchApplication where

-- Native dependent application on the actual finite graded carriers.
-- The output code includes the computed rank, classifier and subject.
-- Fixing the argument externally also supplies a homogeneous unquoter.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Data.Nat.Order using (_≤_)
import PTSNormal as P
import PTSNormalAdequacy as Adequacy
import PTSFragments as F
import PTSFragmentsTyped as Typed
import PTSFragmentsApplication as Application
import FragmentOperationBounds as Bound
import PTSFragmentTypedEnumeration as TypedEnum
import PTSFragmentValues as ValuesEnum
import FiniteSubtypeEnumeration as E
import CumulativeRestriction as Restrict
import NativeFiniteEnumeratedTables as Tables
import NativeFiniteChoicePrograms as Extract
import NativeChurchChoice as Choice
import NativeLeibniz as Arrow
import NativeTyping as Native
import BoundedReduction as Raw
private variable n : Nat

module At (gf gx : Nat) (Γ : F.Con (max gf gx)) {a b : Nat}
  (A : P.Ty (F.readCon Γ) a) (B : P.Ty (P.ext (F.readCon Γ) A) b)
  (data-rank : Nat) where
  private module Apply = Application.Application (F.readCon Γ) A B
  Functions : Set
  Functions = Typed.Fibre gf (F.readCon Γ) (P.Pi A B)
  Arguments : Set
  Arguments = Typed.Fibre gx (F.readCon Γ) A
  output-grade : Nat
  output-grade = Application.AppGrade gf gx
  output-context : F.Con output-grade
  output-context = F.includeCon (Bound.application-context-bound gf gx) Γ
  functions : E.Enumeration Functions
  functions = TypedEnum.At.enumeration gf (F.readCon Γ) (P.Pi A B)
  arguments : E.Enumeration Arguments
  arguments = TypedEnum.At.enumeration gx (F.readCon Γ) A
  results : E.Enumeration (F.Tm output-context)
  results = ValuesEnum.At.enumeration output-context
  apply : Functions → Arguments → F.Tm output-context
  apply f x = Apply.apply-value f x
  classifier : (f : Functions) (x : Arguments)
    → P.tyOf (F.readTm {Γ = output-context} (apply f x))
      ≡ (b , P.instantiate A B (Restrict.value x))
  classifier f x = refl
  subject : (f : Functions) (x : Arguments)
    → F.readTm {Γ = output-context} (apply f x)
      ≡ P.embed (P.instantiate A B (Restrict.value x))
          (P.app A B (Restrict.value f) (Restrict.value x))
  subject f x = refl
  module Program = Tables.Binary data-rank functions arguments results apply
  code-function : Functions → Native.Term n
  code-function = Tables.code data-rank functions
  code-argument : Arguments → Native.Term n
  code-argument = Tables.code data-rank arguments
  code-result : F.Tm output-context → Native.Term n
  code-result = Tables.code data-rank results
  computes : (f : Functions) (x : Arguments)
    → Raw.Steps (Raw.app (Raw.app Program.program (code-function {n = n} f)) (code-argument x))
        (code-result (apply f x))
  computes = Program.computes
  decoded-table : (f : Functions) (x : Arguments)
    → E.decode results (Program.table (E.encode functions f) (E.encode arguments x)) ≡ apply f x
  decoded-table f x = E.decode-encode results
      (apply (E.decode functions (E.encode functions f)) (E.decode arguments (E.encode arguments x)))
    ∙ cong₂ apply (E.decode-encode functions f) (E.decode-encode arguments x)

  -- Each fixed argument has one ordinary result type. This actual program
  -- first computes its finite result selector and then returns an inhabitant
  -- of that type, in the original context. No heterogeneous cast is used.
  module FixedArgument (x : Arguments) where
    ResultType : P.Ty (F.readCon Γ) b
    ResultType = P.instantiate A B (Restrict.value x)
    Results : Set
    Results = Typed.Fibre output-grade (F.readCon Γ) ResultType
    enumeration : E.Enumeration Results
    enumeration = TypedEnum.At.enumeration output-grade (F.readCon Γ) ResultType
    operation : Functions → Results
    operation f = Apply.apply f x
    module Map = Tables.Unary b functions enumeration operation
    native-context : Native.Context (P.length (F.readCon Γ))
    native-context = Adequacy.native (F.readCon Γ)
    native-type : Native.Term (P.length (F.readCon Γ))
    native-type = Adequacy.read-type ResultType
    read : Results → Native.Term (P.length (F.readCon Γ))
    read t = Adequacy.read (P.embed ResultType (Restrict.value t))
    entries : Fin (E.cardinality enumeration) → Native.Term (P.length (F.readCon Γ))
    entries i = read (E.decode enumeration i)
    entries-typed : (i : Fin (E.cardinality enumeration)) → Native.Typ native-context (entries i) native-type
    entries-typed i = Adequacy.typed (P.embed ResultType (Restrict.value (E.decode enumeration i)))
    decoder : Native.Term (P.length (F.readCon Γ))
    decoder = Extract.extract-program b (E.cardinality enumeration) native-type entries
    decoder-typed : Native.Typ native-context decoder
      (Arrow.arrow (Choice.choice b (E.cardinality enumeration)) native-type)
    decoder-typed = Extract.extract-program-typed b (E.cardinality enumeration) entries
      (Adequacy.sorted ResultType) entries-typed
    run : Native.Term (P.length (F.readCon Γ)) → Native.Term (P.length (F.readCon Γ))
    run c = Raw.app decoder (Raw.app Map.program c)
    run-typed : {c : Native.Term (P.length (F.readCon Γ))}
      → Native.Typ native-context c (Choice.choice b (E.cardinality functions))
      → Native.Typ native-context (run c) native-type
    run-typed hc = Arrow.arrow-apply decoder-typed (Map.call-typed hc)
    extracts : (f : Functions)
      → Raw.Steps (run (Tables.code b functions f))
          (Adequacy.read (P.embed ResultType (P.app A B (Restrict.value f) (Restrict.value x))))
    extracts f = Raw.steps-trans (Raw.steps-app Raw.done (Map.computes f))
      (subst (Raw.Steps _) (cong read (E.decode-encode enumeration (operation f)))
        (Extract.extract-program-selector b (E.cardinality enumeration) native-type entries
          (E.encode enumeration (operation f))))
