(** Literal lookup-clause projections and zero/successor separation in EA. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticHornProofs ArithmeticClauseFormula
  ArithmeticGroundHornSyntax ArithmeticCheckerFacts ArithmeticClauseArguments ArithmeticHornCases ArithmeticBinaryConstructors.
Module ArithmeticLookupCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticHornCases.ArithmeticHornCases ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition clause (step:bool):=if step then lookup_successor else lookup_zero.
Definition index (step:bool):=if step then Succ (Var 2) else Zero.
Definition source (step:bool):=if step then Var 3 else Var 1.
Definition output (step:bool):=if step then Var 4 else Var 2.
Lemma head_exact step : head (clause step)=invoke Lookup [binary GExtend (Var 0) (Var 1);index step;output step].
Proof. destruct step;reflexivity. Qed.
Definition details G step T n a b k u
  (HC:derives G (matrix (clause step) T n (invoke Lookup [binary GExtend a b;k;u]))) :
  derives G (And (Eq (Var 0) (up (local_count (clause step)) a))
    (And (Eq (Var 1) (up (local_count (clause step)) b))
      (And (Eq (index step) (up (local_count (clause step)) k))
        (Eq (output step) (up (local_count (clause step)) u))))).
Proof.
  pose proof (argument G (clause step) T n Lookup [binary GExtend (Var 0) (Var 1);index step;output step]
    [binary GExtend a b;k;u] 0 (head_exact step) HC) as HI.
  cbn [nth] in HI;unfold up in HI;rewrite binary_rename in HI.
  apply and_intro;[eapply binary_first;exact HI|].
  apply and_intro;[eapply binary_second;exact HI|].
  apply and_intro.
  - exact (argument G (clause step) T n Lookup [binary GExtend (Var 0) (Var 1);index step;output step]
      [binary GExtend a b;k;u] 1 (head_exact step) HC).
  - exact (argument G (clause step) T n Lookup [binary GExtend (Var 0) (Var 1);index step;output step]
      [binary GExtend a b;k;u] 2 (head_exact step) HC).
Defined.
Definition shift_premise G step T n t (HC:derives G (matrix (clause step) T n t)) :
  derives G (fact (up (local_count (clause step)) T) (up (local_count (clause step)) n) Shift
    [Zero;source step;output step]).
Proof.
  destruct step;
  lazymatch type of HC with derives _ (matrix ?c _ _ _) =>
    lazymatch goal with |-derives _ (fact _ _ Shift ?args) =>
      first [exact (premise G c T n t 2 Shift args ltac:(cbn;lia) eq_refl HC)
      |exact (premise G c T n t 1 Shift args ltac:(cbn;lia) eq_refl HC)]
    end
  end.
Defined.
Definition lookup_premise G T n t (HC:derives G (matrix lookup_successor T n t)) :
  derives G (fact (up 5 T) (up 5 n) Lookup [Var 0;Var 2;Var 3]).
Proof. exact (premise G lookup_successor T n t 1 Lookup [Var 0;Var 2;Var 3] ltac:(cbn;lia) eq_refl HC). Defined.
Definition zero_rejects_successor G W T n g k u B :
  branch lookup_zero G W T n (invoke Lookup [g;Succ k;u]) B.
Proof.
  unfold branch;apply false_elim.
  match goal with |-derives ?C _=>
    pose proof (argument C lookup_zero T n Lookup [binary GExtend (Var 0) (Var 1);Zero;Var 2]
      [g;Succ k;u] 1 eq_refl (here _ _)) as HE
  end.
  eapply imp_elim;[apply arithmetic,successor_nonzero|apply symmetry;exact HE].
Defined.
Definition successor_rejects_zero G W T n g u B :
  branch lookup_successor G W T n (invoke Lookup [g;Zero;u]) B.
Proof.
  unfold branch;apply false_elim.
  match goal with |-derives ?C _=>
    pose proof (argument C lookup_successor T n Lookup [binary GExtend (Var 0) (Var 1);Succ (Var 2);Var 4]
      [g;Zero;u] 1 eq_refl (here _ _)) as HE
  end.
  eapply imp_elim;[apply arithmetic,successor_nonzero|exact HE].
Defined.
End ArithmeticLookupCases.
Print Assumptions ArithmeticLookupCases.details.
Print Assumptions ArithmeticLookupCases.shift_premise.
Print Assumptions ArithmeticLookupCases.lookup_premise.
Print Assumptions ArithmeticLookupCases.zero_rejects_successor.
Print Assumptions ArithmeticLookupCases.successor_rejects_zero.
