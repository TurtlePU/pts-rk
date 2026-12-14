{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalRepresentationObstruction where

-- A faithful concrete representation of the principal normal carrier at one
-- fixed native Tree type. A candidate fixed evaluator computing this data
-- yields the actual decision procedure and work bound in FixedEvaluator.
-- Original quotation occurs only in the correctness SPECIFICATION; the
-- executable input encoder and fixed-program decision never call it.
open import PTSPrelude
open import CombinatoryFixedEvaluator using (Program; Problem; term; pure)
import CombinatoryFixedEvaluator as Fixed
import CombinatoryChurchEncodingSound as Church
import CombinatoryChurchTyping as Typing
import SKSourceEquality as View
import PTSNormal as P
import PTSNormalAdequacy as A
import NativeFaithfulTreeQuotation as Encoding
import NativeChurchTree as Tree
import NativeTyping as N

canonical : Problem → P.Tm P.ε
canonical t = A.reify P.ε (Church.close (term t)) (Typing.closed-typed (pure t))
canonical-complete : (t u : Problem)
  → N.Beta (Church.close (term t)) (Church.close (term u)) → canonical t ≡ canonical u
canonical-complete t u = A.reify-complete P.ε (Typing.closed-typed (pure t)) (Typing.closed-typed (pure u))
canonical-reflect : (t u : Problem) → canonical t ≡ canonical u
  → N.Beta (Church.close (term t)) (Church.close (term u))
canonical-reflect t u = A.reify-reflect P.ε (Typing.closed-typed (pure t)) (Typing.closed-typed (pure u))

representation : Nat → P.Tm P.ε → N.Term zero
representation r t = Encoding.encode r (A.read t)
representation-typed : (r : Nat) (t : P.Tm P.ε)
  → N.Typ N.empty (representation r t) (Tree.code-type r)
representation-typed r t = Encoding.encode-typed r (A.read t)
representation-reflect : (r : Nat) (t u : P.Tm P.ε)
  → N.Beta (representation r t) (representation r u) → t ≡ u
representation-reflect r t u e = A.beta-complete P.ε t u
  (subst (N.Beta (A.read t)) (Encoding.encode-beta-reflect r (A.read t) (A.read u) e) N.beta-refl)

module Candidate (program : Program) (output-rank : Nat) where
  module Run = Fixed.Run program

  -- The semantic obligation of a uniform represented normalizer. Neither
  -- decidability, termination, nor any complexity bound is assumed here.
  Implements : Set
  Implements = (t : Problem) → N.Beta (Run.input (View.forget (term t)))
    (representation output-rank (canonical t))

  faithful : Implements → Run.Faithful
  faithful computes = record
    { preserve = λ t u e → N.beta-trans (computes t)
        (N.beta-trans (subst (N.Beta (representation output-rank (canonical t)))
          (cong (representation output-rank) (canonical-complete t u e)) N.beta-refl)
          (N.beta-sym (computes u)))
    ; reflect = λ t u e → canonical-reflect t u
        (representation-reflect output-rank (canonical t) (canonical u)
          (N.beta-trans (N.beta-sym (computes t)) (N.beta-trans e (computes u))))
    }

  correct = λ (computes : Implements) → Run.correct (faithful computes)
