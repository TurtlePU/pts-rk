(** Explicit common bounds for normal environment constructors. D bounds
    context lengths; W independently bounds actual entry and list codes. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericConstructors ArithmeticScopeConstructors ArithmeticNormalizedFacts ArithmeticNormalConstructors ArithmeticNormalCallBounds ArithmeticNormalEnvironmentShiftSyntax.
Module ArithmeticNormalEnvironmentBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNormalCallBounds.ArithmeticNormalCallBounds ArithmeticNormalEnvironmentShiftSyntax.ArithmeticNormalEnvironmentShiftSyntax.
Definition cover B V W L D:=And (Le (invoke Natural [Zero;Zero]) B) (bounds B V W L D).
Lemma cover_rename B V W L D f : rename_formula f (cover B V W L D)=
  cover (rename_term f B) (rename_term f V) (rename_term f W) (rename_term f L) (rename_term f D).
Proof. unfold cover;cbn [rename_formula];rewrite invoke_rename,bounds_rename;reflexivity. Qed.
Definition call_two_mono G op n m t u (HN:derives G (Le n m)) (HT:derives G (Le t u)) :
  derives G (Le (invoke op [n;t]) (invoke op [m;u])).
Proof. apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HN|apply pair_monotone;[exact HT|apply reflexive]]]. Defined.
Definition lower G B V W L D n (HC:derives G (cover B V W L D)) (HN:derives G (Le n D)) :
  derives G (bounds B V W L n).
Proof.
  apply and_intro.
  - eapply transitive;[apply call_two_mono;[apply successor_monotone;exact HN|apply reflexive]|
      eapply and_left;eapply and_right;exact HC].
  - apply and_intro.
    + eapply transitive;[unfold both_head;apply ArithmeticAdditionOrder.monotone;apply call_two_mono;
        [apply successor_monotone;exact HN|apply reflexive|apply successor_monotone;exact HN|apply reflexive]|
        eapply and_left;eapply and_right;eapply and_right;exact HC].
    + eapply transitive;[apply call_two_mono;[apply successor_monotone;exact HN|apply reflexive]|
        eapply and_right;eapply and_right;eapply and_right;exact HC].
Defined.
Definition invariant_head G B V W L D n E (HC:derives G (cover B V W L D))
  (HN:derives G (Le n (Succ D))) (HE:derives G (Le E W)) : derives G (Le (invoke Context [n;E]) L).
Proof. eapply transitive;[apply call_two_mono;[exact HN|exact HE]|eapply and_right;eapply and_right;eapply and_right;exact HC]. Defined.
Definition normal_head G B V W L D n t (HC:derives G (cover B V W L D))
  (HN:derives G (Le n (Succ D))) (HT:derives G (Le t W)) : derives G (Le (both_head n t) V).
Proof. eapply transitive;[unfold both_head;apply ArithmeticAdditionOrder.monotone;apply call_two_mono;
  [exact HN|exact HT|exact HN|exact HT]|eapply and_left;eapply and_right;eapply and_right;exact HC]. Defined.
Definition fresh G B V W L D R N n
  (MR:derives G (model B R (Succ B))) (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ B) N (Succ V)))
  (HC:derives G (cover B V W L D)) (HN:derives G (Le n D))
  (HT:derives G (Le (unary TVar (nc 0)) W)) : derives G (fact N (Succ V) Lookup [Succ n;unary TVar (nc 0)]).
Proof.
  pose proof (lower G B V W L D n HC HN) as HB.
  pose proof (normal_head G B V W L D (Succ n) (unary TVar (nc 0)) HC (successor_monotone _ _ _ HN) HT) as HCn.
  eapply ArithmeticNormalConstructors.atomic;[exact MN| |eapply transitive;[apply (kind_bound G true)|exact HCn]].
  eapply (ArithmeticNormalConstructors.leaf G true);[exact MN| |eapply transitive;[apply (kind_bound G false)|exact HCn]].
  eapply (ArithmeticScopeConstructors.leaf G true B R (Succ n) (nc 0) Zero).
  - exact MR.
  - apply ArithmeticNumericConstructors.zero;[exact MR|eapply and_left;exact HC].
  - apply successor_monotone,zero.
  - eapply transitive;[apply call_mono;exact HT|eapply and_left;exact HB].
Defined.
End ArithmeticNormalEnvironmentBounds.
Print Assumptions ArithmeticNormalEnvironmentBounds.lower.
Print Assumptions ArithmeticNormalEnvironmentBounds.fresh.
