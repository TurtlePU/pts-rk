(** The complete variable case of typed hereditary substitution.
    A typed environment supplies an actual lookup and type computation.
    Both subject/type workers are constructed in a larger explicit carrier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticFiniteSetActions ArithmeticHornModelSubstitution ArithmeticModelCarrier ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryCarrier ArithmeticHereditaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypedReplacementSyntax.
Module ArithmeticTypedVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax.ArithmeticTypedReplacementSyntax.
Definition head_limit Q r n E a:=query Replace [r;n;E;unary TVar a;worker_bound Q].
Lemma head_limit_rename Q r n E a f : rename_term f (head_limit Q r n E a)=head_limit
 (rename_parameters f Q) (rename_term f r) (rename_term f n) (rename_term f E) (rename_term f a).
Proof. unfold head_limit,query;rewrite invoke_rename;cbn [map];rewrite unary_rename;reflexivity. Qed.
Lemma head_limit_subst Q r n E a f : subst_term f (head_limit Q r n E a)=head_limit
 (subst_parameters f Q) (subst_term f r) (subst_term f n) (subst_term f E) (subst_term f a).
Proof. unfold head_limit,query;rewrite invoke_subst;reflexivity. Qed.
Definition export G Q W U op xs (HQ:derives G (conditions Q))
 (HU:derives G (ArithmeticHereditaryFacts.model W (syntax_table Q) (Succ (syntax_bound Q)) U (Succ W)))
 (CW:derives G (Le (worker_bound Q) W))
 (HF:derives G (fact (worker_table Q) (Succ (worker_bound Q)) (slot op) xs)) : derives G (fact U (Succ W) (slot op) xs).
Proof. exact (ArithmeticHereditaryCarrier.two_model_fact G _ _ _ _ _ _ _ _ op xs CW (reflexive G (syntax_bound Q))
 (original_model G Q HQ) (original_model G Q HQ) (worker_model G Q HQ) HU HF). Defined.
Definition from_values G P Q W U r k C n D E a i A u V
 (MP:derives G (conditions P)) (MQ:derives G (conditions Q))
 (MU:derives G (ArithmeticHereditaryFacts.model W (syntax_table Q) (Succ (syntax_bound Q)) U (Succ W)))
 (CB:derives G (Le (syntax_bound P) (syntax_bound Q))) (CW:derives G (Le (worker_bound Q) W))
 (CH:derives G (Le (head_limit Q r n E a) W))
 (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
 (HG:derives G (get Q E i u)) (HR:derives G (replaced Q r n E A V))
 (HT:derives G (typing Q n D u V)) (NO:derives G (ArithmeticHereditaryNormalSyntax.normal Q n u))
 (HH:derives G (Imp (lambda u) (classified P r k C A))) :
 derives G (result P Q (worker_bound Q) W U r k C n D E (unary TVar a) A).
Proof.
 pose proof (reflects G _ _ (field_bound G (worker_table Q) (Succ (worker_bound Q)) (slot EnvGet) [E;i;u] 2 HG)) as BU.
 pose proof (reflects G _ _ (field_bound G (worker_table Q) (Succ (worker_bound Q)) (slot Replace) [r;n;E;A;V] 4 HR)) as BV.
 eapply introduce;[exact BU|exact BV| |exact (export G Q W U Replace _ MQ MU CW HR)|exact HT|exact NO|].
 - eapply ArithmeticHereditaryConstructors.replace_variable;
   [exact MU|exact (export G Q W U EnvGet _ MQ MU CW HG)|
    exact (ArithmeticModelCarrier.original_fact G _ _ _ _ Natural _ CB (original_model G P MP) (original_model G Q MQ) HN)|].
   eapply transitive;[|exact CH];unfold head_limit,query;apply pair_monotone;[apply reflexive|];
   do 4 (apply pair_monotone;[apply reflexive|]);apply pair_monotone;[exact BU|apply reflexive].
 - apply imp_intro,imp_intro;eapply imp_elim;[apply under,under;exact HH|apply here].
Defined.
Definition from_entry G P Q W U r k C n D E a i A u
 (MP:derives G (conditions P)) (MQ:derives G (conditions Q))
 (MU:derives G (ArithmeticHereditaryFacts.model W (syntax_table Q) (Succ (syntax_bound Q)) U (Succ W)))
 (CB:derives G (Le (syntax_bound P) (syntax_bound Q))) (CW:derives G (Le (worker_bound Q) W))
 (CH:derives G (Le (head_limit Q r n E a) W))
 (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
 (HG:derives G (get Q E i u)) (HE:derives G (entry P Q r k C n D E A u))
 (NO:derives G (ArithmeticHereditaryNormalSyntax.normal Q n u)) :
 derives G (result P Q (worker_bound Q) W U r k C n D E (unary TVar a) A).
Proof.
 pose proof (and_right _ _ _ HE) as HH.
 pose proof (renaming _ _ S MP) as PMP;rewrite conditions_rename in PMP;cbn [map rename_term] in PMP;rewrite ?head_limit_rename in PMP.
 pose proof (renaming _ _ S MQ) as PMQ;rewrite conditions_rename in PMQ;cbn [map rename_term] in PMQ;rewrite ?head_limit_rename in PMQ.
 pose proof (renaming _ _ S MU) as PMU;rewrite ArithmeticHereditaryFacts.model_rename in PMU;cbn [map rename_term] in PMU;rewrite ?head_limit_rename in PMU.
 pose proof (renaming _ _ S CB) as PCB;cbn [rename_formula] in PCB;cbn [map rename_term] in PCB;rewrite ?head_limit_rename in PCB.
 pose proof (renaming _ _ S CW) as PCW;cbn [rename_formula] in PCW;cbn [map rename_term] in PCW;rewrite ?head_limit_rename in PCW.
 pose proof (renaming _ _ S CH) as PCH;cbn [rename_formula] in PCH;cbn [map rename_term] in PCH;rewrite ?head_limit_rename in PCH.
 pose proof (renaming _ _ S HN) as PHN;rewrite fact_rename in PHN;cbn [map rename_term] in PHN;rewrite ?head_limit_rename in PHN.
 pose proof (renaming _ _ S HG) as PHG;rewrite get_rename in PHG;cbn [map rename_term] in PHG;rewrite ?head_limit_rename in PHG.
 pose proof (renaming _ _ S NO) as PNO;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in PNO;cbn [map rename_term] in PNO;rewrite ?head_limit_rename in PNO.
 pose proof (renaming _ _ S HH) as PHH;cbn [rename_formula] in PHH;cbn [map rename_term] in PHH;rewrite ?head_limit_rename in PHH.
 rewrite lambda_rename,classified_rename in PHH.
 eapply ex_elim;[exact (and_left _ _ _ HE)|].
 unfold shift_formula;rewrite result_rename,unary_rename.
 eapply from_values;
 [relax PMP|relax PMQ|relax PMU|relax PCB|relax PCW|relax PCH|relax PHN|relax PHG|
  eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here|relax PNO|relax PHH].
Defined.
Definition variable G P Q W U r k C n D E a i A
 (MP:derives G (conditions P)) (MQ:derives G (conditions Q))
 (MU:derives G (ArithmeticHereditaryFacts.model W (syntax_table Q) (Succ (syntax_bound Q)) U (Succ W)))
 (CB:derives G (Le (syntax_bound P) (syntax_bound Q))) (CW:derives G (Le (worker_bound Q) W))
 (CH:derives G (Le (head_limit Q r n E a) W))
 (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
 (HE:derives G (environment P Q r k C n D E))
 (HK:derives G (Le (Succ i) k)) (HL:derives G (lookup P C i A)) :
 derives G (result P Q (worker_bound Q) W U r k C n D E (unary TVar a) A).
Proof.
 pose proof (renaming _ _ S MP) as PMP;rewrite conditions_rename in PMP;cbn [map rename_term] in PMP;rewrite ?head_limit_rename in PMP.
 pose proof (renaming _ _ S MQ) as PMQ;rewrite conditions_rename in PMQ;cbn [map rename_term] in PMQ;rewrite ?head_limit_rename in PMQ.
 pose proof (renaming _ _ S MU) as PMU;rewrite ArithmeticHereditaryFacts.model_rename in PMU;cbn [map rename_term] in PMU;rewrite ?head_limit_rename in PMU.
 pose proof (renaming _ _ S CB) as PCB;cbn [rename_formula] in PCB;cbn [map rename_term] in PCB;rewrite ?head_limit_rename in PCB.
 pose proof (renaming _ _ S CW) as PCW;cbn [rename_formula] in PCW;cbn [map rename_term] in PCW;rewrite ?head_limit_rename in PCW.
 pose proof (renaming _ _ S CH) as PCH;cbn [rename_formula] in PCH;cbn [map rename_term] in PCH;rewrite ?head_limit_rename in PCH.
 pose proof (renaming _ _ S HN) as PHN;rewrite fact_rename in PHN;cbn [map rename_term] in PHN;rewrite ?head_limit_rename in PHN.
 pose proof (renaming _ _ S HE) as PHE;rewrite environment_rename in PHE;cbn [map rename_term] in PHE;rewrite ?head_limit_rename in PHE.
 eapply ex_elim;[exact (ArithmeticTypedEnvironment.use G P Q r k C n D E i A HE HK HL)|].
 unfold shift_formula;rewrite result_rename,unary_rename.
 eapply from_entry;
 [relax PMP|relax PMQ|relax PMU|relax PCB|relax PCW|relax PCH|relax PHN|
  eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here|].
 eapply ArithmeticTypedEnvironment.normal_entry;[relax PMQ|relax PHE|eapply and_left;eapply and_right;apply here].
Defined.
Definition limit Q r n E a:=Add (worker_bound Q) (head_limit Q r n E a).
Lemma limit_rename Q r n E a f : rename_term f (limit Q r n E a)=limit
 (rename_parameters f Q) (rename_term f r) (rename_term f n) (rename_term f E) (rename_term f a).
Proof. unfold limit;cbn [rename_term];rewrite head_limit_rename;reflexivity. Qed.
Lemma limit_subst Q r n E a f : subst_term f (limit Q r n E a)=limit
 (subst_parameters f Q) (subst_term f r) (subst_term f n) (subst_term f E) (subst_term f a).
Proof. unfold limit;cbn [subst_term];rewrite head_limit_subst;reflexivity. Qed.
Lemma capacity_rename f t : rename_term f (capacity t)=capacity (rename_term f t).
Proof. reflexivity. Qed.
Lemma unary_subst tag a f : subst_term f (unary tag a)=unary tag (subst_term f a).
Proof. unfold unary,atom;rewrite pair_subst,numeral_subst;reflexivity. Qed.
Definition package P Q r k C n D E a A:=BEx (capacity (Succ (limit Q r n E a)))
 (And (ArithmeticHereditaryFacts.model (limit (rename_parameters S Q) (shift_term r) (shift_term n) (shift_term E) (shift_term a))
 (shift_term (syntax_table Q)) (Succ (shift_term (syntax_bound Q))) (Var 0)
 (Succ (limit (rename_parameters S Q) (shift_term r) (shift_term n) (shift_term E) (shift_term a))))
 (result (rename_parameters S P) (rename_parameters S Q) (shift_term (worker_bound Q))
 (limit (rename_parameters S Q) (shift_term r) (shift_term n) (shift_term E) (shift_term a)) (Var 0)
 (shift_term r) (shift_term k) (shift_term C) (shift_term n) (shift_term D) (shift_term E) (unary TVar (shift_term a)) (shift_term A))).
Lemma package_rename P Q r k C n D E a A f : rename_formula f (package P Q r k C n D E a A)=package
 (rename_parameters f P) (rename_parameters f Q) (rename_term f r) (rename_term f k) (rename_term f C) (rename_term f n)
 (rename_term f D) (rename_term f E) (rename_term f a) (rename_term f A).
Proof. unfold package,BEx;cbn [rename_formula rename_term];rewrite ArithmeticHereditaryFacts.model_rename,result_rename;cbn [rename_term];rewrite ?capacity_rename,?limit_rename,?parameters_shift,?rename_shift,?unary_rename;cbn [rename_term lift_rename];rewrite ?limit_rename,?parameters_shift,?rename_shift;reflexivity. Qed.
Definition construct G P Q r k C n D E a i A
 (MP:derives G (conditions P)) (MQ:derives G (conditions Q))
 (CB:derives G (Le (syntax_bound P) (syntax_bound Q)))
 (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
 (HE:derives G (environment P Q r k C n D E))
 (HK:derives G (Le (Succ i) k)) (HL:derives G (lookup P C i A)) : derives G (package P Q r k C n D E a A).
Proof.
 pose proof (renaming _ _ S MP) as PMP;rewrite conditions_rename in PMP;cbn [map rename_term] in PMP;rewrite ?head_limit_rename in PMP.
 pose proof (renaming _ _ S MQ) as PMQ;rewrite conditions_rename in PMQ;cbn [map rename_term] in PMQ;rewrite ?head_limit_rename in PMQ.
 pose proof (renaming _ _ S CB) as PCB;cbn [rename_formula] in PCB;cbn [map rename_term] in PCB;rewrite ?head_limit_rename in PCB.
 pose proof (renaming _ _ S HN) as PHN;rewrite fact_rename in PHN;cbn [map rename_term] in PHN;rewrite ?head_limit_rename in PHN.
 pose proof (renaming _ _ S HE) as PHE;rewrite environment_rename in PHE;cbn [map rename_term] in PHE;rewrite ?head_limit_rename in PHE.
 pose proof (renaming _ _ S HK) as PHK;cbn [rename_formula] in PHK;cbn [map rename_term] in PHK;rewrite ?head_limit_rename in PHK.
 pose proof (renaming _ _ S HL) as PHL;rewrite lookup_rename in PHL;cbn [map rename_term] in PHL;rewrite ?head_limit_rename in PHL.
 eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G (limit Q r n E a) (syntax_table Q) (Succ (syntax_bound Q)) (Succ (limit Q r n E a)))|].
 unfold shift_formula;rewrite package_rename.
 apply (ex_intro _ _ (Var 0));cbn [inst subst_formula subst_term replace_zero];
 rewrite ArithmeticHornModelSubstitution.hereditary_model_subst,result_subst,!limit_subst,!parameters_inst,?unary_subst;
 cbn [subst_term replace_zero];rewrite ?limit_subst,?parameters_inst,?instantiate_shift_term.
 apply and_intro;[eapply and_left;apply here|apply and_intro;[eapply and_right;apply here|]].
 eapply variable;[relax PMP|relax PMQ|eapply and_right;apply here|relax PCB|
  apply extend_right|eapply right_equality;[apply ArithmeticAdditionOrder.commutative|apply extend_right]|relax PHN|relax PHE|relax PHK|relax PHL].
Defined.
End ArithmeticTypedVariable.
Print Assumptions ArithmeticTypedVariable.variable.
Print Assumptions ArithmeticTypedVariable.construct.
