{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchSelfHandler where

-- A concrete native lawful handler: the lower-level indexed Church proof
-- family, with all of its actual constructor methods. The motive rank rises
-- explicitly to the sort of that family; proof depth never changes it.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import ChurchRuleSyntax as Rule
import NativeChurchTree as Tree
import NativeChurchRuleMethods as M
import NativeChurchProofFamily as Family
import NativeChurchConstructorMethods as Constructors
import NativeChurchRuleFold as Fold
import NativeTyping as N
import BoundedReduction as R
private variable n k : Nat

handler : (r q : Nat) (rules : Fin k → Rule.Rule) → Fin k → N.Term n
handler r q rules i = Constructors.Construction.construct r q rules i
handler-typed : (Γ : N.Context n) (r q : Nat) (rules : Fin k → Rule.Rule) (i : Fin k)
  → N.Typ Γ (handler r q rules i) (M.method r (rules i) (Family.family r q rules))
handler-typed Γ r q rules i = Constructors.Construction.typed r q rules i Γ

replay : (r q : Nat) → (Fin k → Rule.Rule) → N.Term n → N.Term n
replay {k = k} r q rules proof = Fold.fold k proof (Family.family r q rules) (handler r q rules)
replay-typed : {Γ : N.Context n} {proof J : N.Term n} (r q : Nat) (rules : Fin k → Rule.Rule)
  → N.Typ Γ J (Tree.code-type r)
  → N.Typ Γ proof (M.proof-type r (M.proof-rank r q rules) rules J)
  → N.Typ Γ (replay r q rules proof) (M.proof-type r q rules J)
replay-typed {Γ = Γ} {J = J} r q rules hJ hp = N.conversion
  (Fold.typed r (M.proof-rank r q rules) rules (handler r q rules) hp
    (Family.family-typed Γ r q rules) (handler-typed Γ r q rules))
  (M.proof-sorted r q rules hJ) (Family.family-beta r q rules J)
