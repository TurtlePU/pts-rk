(** Construct actual instances of relative rules, with explicit local/head
    bounds and separate original and recursive premise deductions. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticSuccessorDeductions ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant
  ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockSubstitution ArithmeticHornInstanceSyntax ArithmeticLocalAssignments
  ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation ArithmeticHornClosureLaws ArithmeticFiniteComprehension
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.
Module ArithmeticRelativeHornConstruction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockSubstitution.ArithmeticBoundedBlockSubstitution
  ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation
  ArithmeticHornClosureLaws.ArithmeticHornClosureLaws ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions.
Lemma matrix_assignment r R m T n t a : subst_formula (assign (local_count (body r)) a) (matrix r R m T n t)=
  And (Eq (subst_term (assign (local_count (body r)) a) (head (body r))) t)
    (And (subst_formula (assign (local_count (body r)) a) (tests (body r)))
      (And (values (predicate T n) (map (subst_term (assign (local_count (body r)) a)) (recursive r)))
        (values (predicate R m) (map (subst_term (assign (local_count (body r)) a)) (external r))))).
Proof. unfold matrix;cbn [subst_formula];rewrite !values_subst,!assign_up;reflexivity. Qed.
Definition rule_instance G r V R m T n a t
  (HB:forall i,i<local_count (body r)->derives G (Le (a i) V))
  (HE:derives G (Eq (subst_term (assign (local_count (body r)) a) (head (body r))) t))
  (HG:derives G (subst_formula (assign (local_count (body r)) a) (tests (body r))))
  (HP:derives G (values (predicate T n) (map (subst_term (assign (local_count (body r)) a)) (recursive r))))
  (HX:derives G (values (predicate R m) (map (subst_term (assign (local_count (body r)) a)) (external r)))) :
  derives G (rule_at r V R m T n t).
Proof.
  rewrite rule_exact,<-(tail_formula (local_count (body r)) a
    (exists_block (local_count (body r)) V (matrix r R m T n t))).
  apply ArithmeticBoundedBlockSubstitution.introduce.
  - intros i Hi;rewrite tail_term,assign_before by exact Hi;apply HB,Hi.
  - rewrite matrix_assignment;apply and_intro;[exact HE|apply and_intro;[exact HG|apply and_intro;assumption]].
Defined.
Definition select_rule k : forall P r V R m T n t G,nth_error P k=Some r->
  derives G (rule_at r V R m T n t)->derives G (program_at P V R m T n t).
Proof. induction k;intros [|s P] r V R m T n t G E H;cbn [nth_error] in E;try discriminate.
  - inversion E;subst;apply or_left;exact H.
  - apply or_right;eapply IHk;[exact E|exact H]. Defined.
Definition instance G P r k V R m T n a t (E:nth_error P k=Some r)
  (HL:derives G (least (operator P (shift_term V) (shift_term R) (shift_term m)) T n))
  (HB:forall i,i<local_count (body r)->derives G (Le (a i) V))
  (HE:derives G (Eq (subst_term (assign (local_count (body r)) a) (head (body r))) t))
  (HG:derives G (subst_formula (assign (local_count (body r)) a) (tests (body r))))
  (HP:derives G (values (predicate T n) (map (subst_term (assign (local_count (body r)) a)) (recursive r))))
  (HX:derives G (values (predicate R m) (map (subst_term (assign (local_count (body r)) a)) (external r))))
  (HT:derives G (Le (Succ t) n)) : derives G (And (Le (Succ t) n) (member T t)).
Proof.
  pose proof (select_rule k P r V R m T n t G E (rule_instance G r V R m T n a t HB HE HG HP HX)) as D.
  unfold program_at in D;rewrite instance_formula in D.
  apply and_intro;[exact HT|].
  eapply imp_elim;[eapply use_closed;[apply least_closed;exact HL|exact HT]|exact D].
Defined.
End ArithmeticRelativeHornConstruction.
Print Assumptions ArithmeticRelativeHornConstruction.rule_instance.
Print Assumptions ArithmeticRelativeHornConstruction.instance.
