(** Shared extraction from the three ORIGINAL variable-substitution clauses.
    All numeric witnesses, guards and outputs come from the literal matrix. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCallCongruence ArithmeticTreeDeductions ArithmeticHornProofs
  ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticClauseArguments
  ArithmeticNaturalFunctionality.
Module ArithmeticSubstitutionVariableCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallCongruence.ArithmeticCallCongruence
  ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticNaturalFunctionality.ArithmeticNaturalFunctionality.
Inductive mode:=Below|Selected|Above.
Definition clause q:=match q with Below=>subst_below|Selected=>subst_selected|Above=>subst_above end.
Definition number q:=match q with Below=>Var 3|Selected=>Var 0|Above=>Succ (Var 4) end.
Definition output q:=match q with Below=>unary TVar (Var 2)|Selected=>Var 1|Above=>unary TVar (Var 3) end.
Definition size q:=match q with Below=>4|Selected=>3|Above=>5 end.
Lemma local_size q : local_count (clause q)=size q.
Proof. destruct q;reflexivity. Qed.
Lemma head_exact q : head (clause q)=invoke Substitute [Var 0;Var 1;unary TVar (Var 2);output q].
Proof. destruct q;reflexivity. Qed.
Definition input_fact G q T n t (HC:derives G (matrix (clause q) T n t)) :
  derives G (fact (up (local_count (clause q)) T) (up (local_count (clause q)) n) Natural [Var 2;number q]).
Proof. apply (premise G (clause q) T n t 1 Natural [Var 2;number q]);
  [destruct q;cbn;lia|destruct q;reflexivity|exact HC]. Defined.
Definition input_agreement G q W T k v a i u
  (HL:derives G (model (up (local_count (clause q)) W) (up (local_count (clause q)) T)
    (Succ (up (local_count (clause q)) W))))
  (HN:derives G (fact (up (local_count (clause q)) T) (Succ (up (local_count (clause q)) W)) Natural
    [up (local_count (clause q)) a;up (local_count (clause q)) i]))
  (HC:derives G (matrix (clause q) T (Succ W) (invoke Substitute [k;v;unary TVar a;u]))) :
  derives G (And (Eq (Var 0) (up (local_count (clause q)) k))
    (And (Eq (Var 1) (up (local_count (clause q)) v)) (Eq (number q) (up (local_count (clause q)) i)))).
Proof.
  pose proof (argument G (clause q) T (Succ W) Substitute
    [Var 0;Var 1;unary TVar (Var 2);output q] [k;v;unary TVar a;u] 2 (head_exact q) HC) as HE.
  cbn [nth] in HE;unfold up in HE;rewrite ArithmeticArgumentPruning.unary_rename in HE.
  assert (HF:derives G (fact (up (local_count (clause q)) T) (Succ (up (local_count (clause q)) W))
    Natural [up (local_count (clause q)) a;number q])).
  { eapply two_equal;[eapply unary_injective;exact HE|apply eq_reflexivity|exact (input_fact G q T (Succ W) _ HC)]. }
  apply and_intro.
  - exact (argument G (clause q) T (Succ W) Substitute
      [Var 0;Var 1;unary TVar (Var 2);output q] [k;v;unary TVar a;u] 0 (head_exact q) HC).
  - apply and_intro.
    + exact (argument G (clause q) T (Succ W) Substitute
        [Var 0;Var 1;unary TVar (Var 2);output q] [k;v;unary TVar a;u] 1 (head_exact q) HC).
    + eapply natural_unique;[exact HL|exact HF|exact HN].
Defined.
Definition output_equation G q T n k v a u
  (HC:derives G (matrix (clause q) T n (invoke Substitute [k;v;unary TVar a;u]))) :
  derives G (Eq (output q) (up (local_count (clause q)) u)).
Proof. exact (argument G (clause q) T n Substitute
  [Var 0;Var 1;unary TVar (Var 2);output q] [k;v;unary TVar a;u] 3 (head_exact q) HC). Defined.
End ArithmeticSubstitutionVariableCases.
Print Assumptions ArithmeticSubstitutionVariableCases.input_fact.
Print Assumptions ArithmeticSubstitutionVariableCases.input_agreement.
Print Assumptions ArithmeticSubstitutionVariableCases.output_equation.
