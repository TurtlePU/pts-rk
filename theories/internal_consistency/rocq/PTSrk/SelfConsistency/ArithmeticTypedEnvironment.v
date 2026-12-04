(** Rules for the bounded typed-environment formula. Each use returns an
    actual lookup and a constructed replacement/type witness. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormalOperations
 ArithmeticTypedEnvironmentSyntax.
Module ArithmeticTypedEnvironment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition lambda_intro G a b : derives G (lambda (binary TLam a b)).
Proof.
 unfold lambda;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>b|_=>a end)).
 - intros [|[|z]] Hz;try lia;apply forget_successor;[apply second_bound|apply first_bound].
 - rewrite lambda_point_subst,assign_up;cbn [subst_term];apply eq_reflexivity.
Defined.
Definition class_intro G P r k C A a av
 (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;av]))
 (HR:derives G (Le av r)) (HT:derives G (typing P k C A (unary TSort a))) :
 derives G (classified P r k C A).
Proof.
 unfold classified;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>av|_=>a end)).
 - intros [|[|z]] Hz;try lia;unfold range;eapply transitive;
   [apply reflects;exact (field_bound G (syntax_table P) (Succ (syntax_bound P)) Natural [a;av] 1 HN)|apply extend_right|
    apply reflects;exact (field_bound G (syntax_table P) (Succ (syntax_bound P)) Natural [a;av] 0 HN)|apply extend_right].
 - rewrite class_point_subst,parameters_assign,!assign_up;cbn [subst_term];apply and_intro;[exact HN|apply and_intro;assumption].
Defined.
Definition replacement_intro G P r n D E A u V
 (HR:derives G (replaced P r n E A V)) (HT:derives G (typing P n D u V)) :
 derives G (replacement P r n D E A u).
Proof.
 apply (ex_intro _ _ V);cbn [inst subst_formula subst_term replace_zero];rewrite value_subst,parameters_inst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[|apply and_intro;assumption].
 apply reflects;exact (field_bound G (worker_table P) (Succ (worker_bound P))
  (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [r;n;E;A;V] 4 HR).
Defined.
Definition witness_intro G P Q r k C n D E i A u
 (HG:derives G (get Q E i u)) (HE:derives G (entry P Q r k C n D E A u)) :
 derives G (witness P Q r k C n D E i A).
Proof.
 apply (ex_intro _ _ u);cbn [inst subst_formula subst_term replace_zero];rewrite witness_point_subst,!parameters_inst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[|apply and_intro;assumption].
 apply reflects;exact (field_bound G (worker_table Q) (Succ (worker_bound Q))
  (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet) [E;i;u] 2 HG).
Defined.
Definition use_entries G P Q r k C n D E i A (HE:derives G (entries P Q r k C n D E))
 (HK:derives G (Le (Succ i) k)) (HL:derives G (lookup P C i A)) :
 derives G (witness P Q r k C n D E i A).
Proof.
 pose (a:=fun z=>match z with 0=>A|_=>i end).
 assert (HA:forall z,z<2->derives G (Le (a z) (syntax_bound P))).
 { intros [|[|z]] Hz;try lia;unfold a;apply reflects;
   [exact (field_bound G (syntax_table P) (Succ (syntax_bound P)) Lookup [C;i;A] 2 HL)|
    exact (field_bound G (syntax_table P) (Succ (syntax_bound P)) Lookup [C;i;A] 1 HL)]. }
 pose proof (assigned 2 G (syntax_bound P) _ a HA HE) as H;rewrite point_subst,!parameters_assign,!assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ H HK) HL).
Defined.
Definition use G P Q r k C n D E i A (HE:derives G (environment P Q r k C n D E))
 (HK:derives G (Le (Succ i) k)) (HL:derives G (lookup P C i A)) :
 derives G (witness P Q r k C n D E i A).
Proof. eapply use_entries;[eapply and_right;eapply and_right;exact HE|exact HK|exact HL]. Defined.
Definition normal_entry G P Q r k C n D E i u (HM:derives G (conditions Q))
 (HE:derives G (environment P Q r k C n D E)) (HG:derives G (get Q E i u)) :
 derives G (ArithmeticHereditaryNormalSyntax.normal Q n u).
Proof. eapply ArithmeticHereditaryNormalOperations.lookup_normal;[exact HM|eapply and_left;eapply and_right;exact HE|exact HG]. Defined.
End ArithmeticTypedEnvironment.
Print Assumptions ArithmeticTypedEnvironment.class_intro.
Print Assumptions ArithmeticTypedEnvironment.replacement_intro.
Print Assumptions ArithmeticTypedEnvironment.use.
Print Assumptions ArithmeticTypedEnvironment.normal_entry.
