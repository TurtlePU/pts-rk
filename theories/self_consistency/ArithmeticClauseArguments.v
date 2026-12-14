(** Actual EA projections from a literal bounded clause matrix. Every premise
    projection preserves its carrier guard. No native operation table is used. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticCallArguments ArithmeticArgumentPruning
  ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCheckerFacts ArithmeticHornCases.
Module ArithmeticClauseArguments.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticHornCases.ArithmeticHornCases.
Definition argument G c T n op args qs i (EH:head c=invoke op args)
  (H:derives G (matrix c T n (invoke op qs))) :
  derives G (Eq (nth i args Zero) (up (local_count c) (nth i qs Zero))).
Proof.
  pose proof (and_left _ _ _ H) as HE;change (derives G (Eq (head c) (up (local_count c) (invoke op qs)))) in HE.
  rewrite EH in HE;unfold up in HE;rewrite invoke_rename in HE.
  pose proof (ArithmeticCallArguments.argument G op op args _ i HE) as D.
  rewrite ArithmeticArgumentPruning.nth_rename in D;exact D.
Defined.
Definition tests G c T n t (H:derives G (matrix c T n t)) : derives G (ArithmeticClauseInvariant.tests c).
Proof. eapply and_left;eapply and_right;exact H. Defined.
Definition value_nth ts : forall G I j,j<length ts->derives G (values I ts)->derives G (inst (nth j ts Zero) I).
Proof. induction ts as [|t ts IH];intros G I [|j] Hj H;try (cbn in Hj;exfalso;lia).
  - eapply and_left;exact H.
  - apply IH;[cbn in Hj;lia|eapply and_right;exact H].
Defined.
Definition premise G c T n t j op args (HJ:j<length (premises c))
  (HE:nth j (premises c) Zero=invoke op args) (H:derives G (matrix c T n t)) :
  derives G (fact (up (local_count c) T) (up (local_count c) n) op args).
Proof.
  pose proof (value_nth (premises c) G (predicate (up (local_count c) T) (up (local_count c) n)) j HJ
    (and_right _ _ _ (and_right _ _ _ H))) as D.
  rewrite HE,predicate_inst in D;exact D.
Defined.
Definition copied G c T n op args qs i j (EH:head c=invoke op args) (EQ:nth i args Zero=nth j args Zero)
  (H:derives G (matrix c T n (invoke op qs))) :
  derives G (Eq (up (local_count c) (nth i qs Zero)) (up (local_count c) (nth j qs Zero))).
Proof.
  pose proof (argument G c T n op args qs i EH H) as HI;rewrite EQ in HI.
  eapply transitivity;[apply symmetry;exact HI|exact (argument G c T n op args qs j EH H)].
Defined.
Definition copy_branch c G V T n op args qs i j (EH:head c=invoke op args) (EQ:nth i args Zero=nth j args Zero) :
  branch c G V T n (invoke op qs) (Eq (nth i qs Zero) (nth j qs Zero)).
Proof. unfold branch;change (derives (matrix c T n (invoke op qs)::context (local_count c) V G)
  (Eq (up (local_count c) (nth i qs Zero)) (up (local_count c) (nth j qs Zero)))).
  eapply copied;[exact EH|exact EQ|apply here].
Defined.
End ArithmeticClauseArguments.
Print Assumptions ArithmeticClauseArguments.argument.
Print Assumptions ArithmeticClauseArguments.premise.
Print Assumptions ArithmeticClauseArguments.copy_branch.
