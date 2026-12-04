(** Introduce an arbitrary literal ORIGINAL clause instance inside its actual
    finite least relation. Local bounds, arithmetic guards, premise carrier
    guards and the newly produced head bound remain explicit deductions. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticSuccessorDeductions ArithmeticHornProofs ArithmeticClauseFormula
  ArithmeticClauseInvariant ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockSubstitution
  ArithmeticHornInstanceSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation ArithmeticHornClosureLaws ArithmeticCheckerFacts ArithmeticCheckerRules.
Module ArithmeticGroundClauseConstruction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockSubstitution.ArithmeticBoundedBlockSubstitution
  ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation ArithmeticHornClosureLaws.ArithmeticHornClosureLaws
  ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition clause_instance G c V T n a t
  (HB:forall i,i<local_count c->derives G (Le (a i) V))
  (HE:derives G (Eq (subst_term (assign (local_count c) a) (head c)) t))
  (HG:derives G (subst_formula (assign (local_count c) a) (tests c)))
  (HP:derives G (values (predicate T n) (map (subst_term (assign (local_count c) a)) (premises c)))) :
  derives G (clause_at c V T n t).
Proof.
  rewrite clause_exact, <-(tail_formula (local_count c) a (exists_block (local_count c) V (matrix c T n t))).
  apply ArithmeticBoundedBlockSubstitution.introduce.
  - intros i Hi;rewrite tail_term,assign_before by exact Hi;apply HB,Hi.
  - rewrite matrix_assignment;apply and_intro;[exact HE|apply and_intro;assumption].
Defined.
Definition program_instance G P c k V T n a t (E:nth_error P k=Some c)
  (HB:forall i,i<local_count c->derives G (Le (a i) V))
  (HE:derives G (Eq (subst_term (assign (local_count c) a) (head c)) t))
  (HG:derives G (subst_formula (assign (local_count c) a) (tests c)))
  (HP:derives G (values (predicate T n) (map (subst_term (assign (local_count c) a)) (premises c)))) :
  derives G (program_at P V T n t).
Proof. eapply select_clause;[exact E|exact (clause_instance G c V T n a t HB HE HG HP)]. Defined.
Definition original_instance G c k W T a t
  (E:nth_error ArithmeticCheckerRules.program k=Some c)
  (HL:derives G (model W T (Succ W)))
  (HB:forall i,i<local_count c->derives G (Le (a i) W))
  (HE:derives G (Eq (subst_term (assign (local_count c) a) (head c)) t))
  (HG:derives G (subst_formula (assign (local_count c) a) (tests c)))
  (HP:derives G (values (predicate T (Succ W)) (map (subst_term (assign (local_count c) a)) (premises c))))
  (HT:derives G (Le t W)) : derives G (And (Le (Succ t) (Succ W)) (ArithmeticFiniteComprehension.ArithmeticFiniteComprehension.member T t)).
Proof.
  pose proof (program_instance G ArithmeticCheckerRules.program c k W T (Succ W) a t E HB HE HG HP) as D.
  unfold program_at in D;rewrite instance_formula in D.
  apply and_intro;[apply successor_monotone;exact HT|].
  eapply imp_elim;[eapply use_closed;[apply least_closed;exact HL|apply successor_monotone;exact HT]|exact D].
Defined.
End ArithmeticGroundClauseConstruction.
Print Assumptions ArithmeticGroundClauseConstruction.clause_instance.
Print Assumptions ArithmeticGroundClauseConstruction.program_instance.
Print Assumptions ArithmeticGroundClauseConstruction.original_instance.
