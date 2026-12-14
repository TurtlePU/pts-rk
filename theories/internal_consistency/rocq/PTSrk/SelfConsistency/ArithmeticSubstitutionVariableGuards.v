(** Actual EA separation of the below, selected and above substitution cases.
    The comparisons are derived from the original clause tests and numeral facts. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
  ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticCheckerFacts
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticHornCases ArithmeticClauseArguments
  ArithmeticSubstitutionVariableCases.
Module ArithmeticSubstitutionVariableGuards.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHornCases.ArithmeticHornCases
  ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases.
Definition side q i k:=match q with Below=>Le (Succ i) k|Selected=>Eq i k|Above=>Le (Succ k) i end.
Lemma side_rename q i k f : rename_formula f (side q i k)=side q (rename_term f i) (rename_term f k).
Proof. destruct q;reflexivity. Qed.
Definition strict_equal G i k (HB:derives G (Le (Succ i) k)) (HE:derives G (Eq i k)) : derives G Bot.
Proof. eapply imp_elim;[apply successor_impossible|].
  eapply right_equality;[apply symmetry;exact HE|exact HB]. Defined.
Definition opposed G i k (HB:derives G (Le (Succ i) k)) (HA:derives G (Le (Succ k) i)) : derives G Bot.
Proof. eapply imp_elim;[apply successor_impossible|].
  eapply ArithmeticOrderDeductions.transitive;[exact HB|apply forget_successor;exact HA]. Defined.
Definition side_conflict G q r i k (HNE:q<>r)
  (HQ:derives G (side q i k)) (HR:derives G (side r i k)) : derives G Bot.
Proof.
  destruct q,r;try (exfalso;apply HNE;reflexivity).
  - exact (strict_equal G i k HQ HR).
  - exact (opposed G i k HQ HR).
  - exact (strict_equal G i k HR HQ).
  - eapply strict_equal;[exact HR|apply symmetry;exact HQ].
  - exact (opposed G i k HR HQ).
  - eapply strict_equal;[exact HQ|apply symmetry;exact HR].
Defined.
Definition clause_side G q T W k v a i u
  (HI:derives G (And (Eq (Var 0) (up (local_count (clause q)) k))
    (And (Eq (Var 1) (up (local_count (clause q)) v)) (Eq (number q) (up (local_count (clause q)) i)))))
  (HC:derives G (matrix (clause q) T (Succ W) (invoke Substitute [k;v;unary TVar a;u]))) :
  derives G (side q (up (local_count (clause q)) i) (up (local_count (clause q)) k)).
Proof.
  pose proof (and_left _ _ _ HI) as Hcut.
  pose proof (and_right _ _ _ (and_right _ _ _ HI)) as Hnum.
  destruct q;cbn [side].
  - eapply right_equality;[exact Hcut|].
    eapply left_equality;[apply successor;exact Hnum|].
    exact (and_left _ _ _ (tests G subst_below T (Succ W) (invoke Substitute [k;v;unary TVar a;u]) HC)).
  - eapply ArithmeticEquality.transitivity;[apply symmetry;exact Hnum|exact Hcut].
  - eapply right_equality;[exact Hnum|].
    eapply left_equality;[apply successor;exact Hcut|].
    apply successor_monotone.
    exact (and_left _ _ _ (tests G subst_above T (Succ W) (invoke Substitute [k;v;unary TVar a;u]) HC)).
Defined.
Definition reject G q r W T k v a i u out (HNE:q<>r)
  (HL:derives G (model W T (Succ W))) (HN:derives G (fact T (Succ W) Natural [a;i]))
  (HQ:derives G (side q i k)) :
  branch (clause r) G W T (Succ W) (invoke Substitute [k;v;unary TVar a;u]) (Eq u out).
Proof.
  unfold branch;apply false_elim.
  pose proof (push (local_count (clause r)) W G _ HL) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push (local_count (clause r)) W G _ HN) as Hnum;unfold raise in Hnum;rewrite fact_rename in Hnum;cbn [map] in Hnum.
  pose proof (push (local_count (clause r)) W G _ HQ) as Hside;unfold raise in Hside;rewrite side_rename in Hside.
  match goal with |-derives ?C _=>
    assert (HI:derives C (And (Eq (Var 0) (up (local_count (clause r)) k))
      (And (Eq (Var 1) (up (local_count (clause r)) v)) (Eq (number r) (up (local_count (clause r)) i)))))
      by (eapply input_agreement;[apply under;exact Hmodel|apply under;exact Hnum|apply here]);
    assert (HR:derives C (side r (up (local_count (clause r)) i) (up (local_count (clause r)) k)))
      by (eapply clause_side;[exact HI|apply here])
  end.
  eapply side_conflict;[exact HNE|apply under;exact Hside|exact HR].
Defined.
End ArithmeticSubstitutionVariableGuards.
Print Assumptions ArithmeticSubstitutionVariableGuards.side_conflict.
Print Assumptions ArithmeticSubstitutionVariableGuards.clause_side.
Print Assumptions ArithmeticSubstitutionVariableGuards.reject.
