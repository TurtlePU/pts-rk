(** A typed environment with independent source, worker and destination typing
    models. Its witnesses are bounded by a FIELD envelope, not by a table
    carrier. All four component relations are the original literal formulas. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticJointStructuralCases ArithmeticTypedReplacementSyntax ArithmeticBoundedClauseSyntax ArithmeticClauseAssignments ArithmeticStructuralCallBounds.
Module ArithmeticJointEnvironment.
Import ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticWitnessAssignments.ArithmeticWitnessAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition value P N Q r k C n D E i A u V:=And (get N E i u)
 (And (replaced N r n E A V) (And (typing Q n D u V)
 (Imp (lambda u) (classified P r k C A)))).
Definition witness P N Q L r k C n D E i A:=exists_block 2 L
 (value (up_parameters 2 P) (up_parameters 2 N) (up_parameters 2 Q)
 (up 2 r) (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (up 2 i) (up 2 A) (Var 1) (Var 0)).
Definition point P N Q L r k C n D E i A:=Imp (Le (Succ i) k)
 (Imp (lookup P C i A) (witness P N Q L r k C n D E i A)).
Definition entries P N Q L r k C n D E:=alls 2 (syntax_bound P)
 (point (up_parameters 2 P) (up_parameters 2 N) (up_parameters 2 Q)
 (up 2 L) (up 2 r) (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (Var 1) (Var 0)).
Definition environment P N Q L r k C n D E:=And (scoped N n k E)
 (And (ArithmeticHereditaryNormalSyntax.environment N n E) (entries P N Q L r k C n D E)).
Lemma value_bounded P N Q r k C n D E i A u V : bounded (value P N Q r k C n D E i A u V).
Proof. unfold value;apply bounded_and;[apply get_bounded|apply bounded_and;[apply replaced_bounded|
 apply bounded_and;[apply typing_bounded|apply bounded_imp;[apply lambda_bounded|apply classified_bounded]]]]. Qed.
Lemma witness_bounded P N Q L r k C n D E i A : bounded (witness P N Q L r k C n D E i A).
Proof. apply exists_bounded,value_bounded. Qed.
Lemma point_bounded P N Q L r k C n D E i A : bounded (point P N Q L r k C n D E i A).
Proof. apply bounded_imp;[constructor|apply bounded_imp;[apply lookup_bounded|apply witness_bounded]]. Qed.
Lemma entries_bounded P N Q L r k C n D E : bounded (entries P N Q L r k C n D E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma environment_bounded P N Q L r k C n D E : bounded (environment P N Q L r k C n D E).
Proof. apply bounded_and;[apply scoped_bounded|apply bounded_and;
 [apply ArithmeticHereditaryNormalSyntax.environment_bounded|apply entries_bounded]]. Qed.
Lemma value_rename P N Q r k C n D E i A u V f : rename_formula f (value P N Q r k C n D E i A u V)=value (rename_parameters f P) (rename_parameters f N) (rename_parameters f Q) (rename_term f r) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f i) (rename_term f A) (rename_term f u) (rename_term f V).
Proof. unfold value;cbn [rename_formula];rewrite get_rename,replaced_rename,typing_rename,lambda_rename,classified_rename;reflexivity. Qed.
Lemma witness_rename P N Q L r k C n D E i A f : rename_formula f (witness P N Q L r k C n D E i A)=witness (rename_parameters f P) (rename_parameters f N) (rename_parameters f Q) (rename_term f L) (rename_term f r) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f i) (rename_term f A).
Proof. unfold witness;rewrite block_rename,value_rename,!up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_rename P N Q L r k C n D E i A f : rename_formula f (point P N Q L r k C n D E i A)=point (rename_parameters f P) (rename_parameters f N) (rename_parameters f Q) (rename_term f L) (rename_term f r) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f i) (rename_term f A).
Proof. unfold point;cbn [rename_formula];rewrite lookup_rename,witness_rename;reflexivity. Qed.
Lemma entries_rename P N Q L r k C n D E f : rename_formula f (entries P N Q L r k C n D E)=entries (rename_parameters f P) (rename_parameters f N) (rename_parameters f Q) (rename_term f L) (rename_term f r) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E).
Proof. unfold entries;rewrite all_block_rename,point_rename,!up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma environment_rename P N Q L r k C n D E f : rename_formula f (environment P N Q L r k C n D E)=environment (rename_parameters f P) (rename_parameters f N) (rename_parameters f Q) (rename_term f L) (rename_term f r) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E).
Proof. unfold environment;cbn [rename_formula];rewrite scoped_rename,ArithmeticHereditaryNormalSyntax.environment_rename,entries_rename;reflexivity. Qed.
Lemma value_subst P N Q r k C n D E i A u V f : subst_formula f (value P N Q r k C n D E i A u V)=value (subst_parameters f P) (subst_parameters f N) (subst_parameters f Q) (subst_term f r) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f i) (subst_term f A) (subst_term f u) (subst_term f V).
Proof. unfold value;cbn [subst_formula];rewrite get_subst,replaced_subst,typing_subst,lambda_subst,classified_subst;reflexivity. Qed.
Lemma witness_subst P N Q L r k C n D E i A f : subst_formula f (witness P N Q L r k C n D E i A)=witness (subst_parameters f P) (subst_parameters f N) (subst_parameters f Q) (subst_term f L) (subst_term f r) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f i) (subst_term f A).
Proof. unfold witness;rewrite ArithmeticGroundHornSyntax.block_subst,value_subst,!up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma point_subst P N Q L r k C n D E i A f : subst_formula f (point P N Q L r k C n D E i A)=point (subst_parameters f P) (subst_parameters f N) (subst_parameters f Q) (subst_term f L) (subst_term f r) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f i) (subst_term f A).
Proof. unfold point;cbn [subst_formula];rewrite lookup_subst,witness_subst;reflexivity. Qed.
Lemma entries_subst P N Q L r k C n D E f : subst_formula f (entries P N Q L r k C n D E)=entries (subst_parameters f P) (subst_parameters f N) (subst_parameters f Q) (subst_term f L) (subst_term f r) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E).
Proof. unfold entries;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma environment_subst P N Q L r k C n D E f : subst_formula f (environment P N Q L r k C n D E)=environment (subst_parameters f P) (subst_parameters f N) (subst_parameters f Q) (subst_term f L) (subst_term f r) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E).
Proof. unfold environment;cbn [subst_formula];rewrite scoped_subst,ArithmeticHereditaryNormalSyntax.environment_subst,entries_subst;reflexivity. Qed.

Definition witness_intro G P N Q L r k C n D E i A u V
 (HU:derives G (Le u L)) (HV:derives G (Le V L))
 (HG:derives G (get N E i u)) (HR:derives G (replaced N r n E A V))
 (HT:derives G (typing Q n D u V))
 (HH:derives G (Imp (lambda u) (classified P r k C A))) :
 derives G (witness P N Q L r k C n D E i A).
Proof.
 unfold witness;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>V|_=>u end)).
 - intros [|[|z]] H;try lia;assumption.
 - rewrite value_subst,!parameters_assign,!assign_up;cbn [subst_term].
   apply and_intro;[exact HG|apply and_intro;[exact HR|apply and_intro;assumption]].
Defined.
Definition use_entries G P N Q L r k C n D E i A
 (HE:derives G (entries P N Q L r k C n D E))
 (HK:derives G (Le (Succ i) k)) (HL:derives G (lookup P C i A)) :
 derives G (witness P N Q L r k C n D E i A).
Proof.
 pose (a:=fun z=>match z with 0=>A|_=>i end).
 assert (HA:forall z,z<2->derives G (Le (a z) (syntax_bound P))).
 { intros [|[|z]] Hz;try lia;unfold a;apply reflects;
   [exact (field_bound G (syntax_table P) (Succ (syntax_bound P)) Lookup [C;i;A] 2 HL)|
    exact (field_bound G (syntax_table P) (Succ (syntax_bound P)) Lookup [C;i;A] 1 HL)]. }
 pose proof (assigned 2 G (syntax_bound P) _ a HA HE) as H;
 rewrite point_subst,!parameters_assign,!assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ H HK) HL).
Defined.
Definition use G P N Q L r k C n D E i A
 (HE:derives G (environment P N Q L r k C n D E))
 (HK:derives G (Le (Succ i) k)) (HL:derives G (lookup P C i A)) :
 derives G (witness P N Q L r k C n D E i A).
Proof. eapply use_entries;[eapply and_right;eapply and_right;exact HE|exact HK|exact HL]. Defined.

Definition head_limit r n E a L:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace
 [r;n;E;unary TVar a;L].
Lemma head_limit_rename r n E a L f : rename_term f (head_limit r n E a L)=head_limit
 (rename_term f r) (rename_term f n) (rename_term f E) (rename_term f a) (rename_term f L).
Proof. unfold head_limit,ArithmeticHereditaryProgram.query;rewrite invoke_rename;cbn [map];rewrite unary_rename;reflexivity. Qed.
Lemma head_limit_subst r n E a L f : subst_term f (head_limit r n E a L)=head_limit
 (subst_term f r) (subst_term f n) (subst_term f E) (subst_term f a) (subst_term f L).
Proof. unfold head_limit,ArithmeticHereditaryProgram.query;rewrite invoke_subst;reflexivity. Qed.

Definition variable G P N Q L r k C n D E a i A
 (MN:derives G (conditions N)) (MQ:derives G (conditions Q))
 (CB:derives G (Le (syntax_bound N) (syntax_bound Q)))
 (CN:derives G (Le (normal_bound N) (normal_bound Q)))
 (HE:derives G (environment P N Q L r k C n D E))
 (HN:derives G (fact (syntax_table N) (Succ (syntax_bound N)) Natural [a;i]))
 (HK:derives G (Le (Succ i) k)) (HL:derives G (lookup P C i A))
 (HC:derives G (Le (head_limit r n E a L) (worker_bound N))) :
 derives G (ArithmeticTypedReplacementSyntax.result P Q L (worker_bound N) (worker_table N)
 r k C n D E (unary TVar a) A).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ HE)) as NE.
 pose proof (push 2 L G _ MN) as PMN;unfold raise in PMN;rewrite conditions_rename in PMN.
 pose proof (push 2 L G _ MQ) as PMQ;unfold raise in PMQ;rewrite conditions_rename in PMQ.
 pose proof (push 2 L G _ CB) as PCB;unfold raise in PCB;cbn [rename_formula] in PCB.
 pose proof (push 2 L G _ CN) as PCN;unfold raise in PCN;cbn [rename_formula] in PCN.
 pose proof (push 2 L G _ NE) as PNE;unfold raise in PNE;rewrite ArithmeticHereditaryNormalSyntax.environment_rename in PNE.
 pose proof (push 2 L G _ HN) as PHN;unfold raise in PHN;rewrite fact_rename in PHN;cbn [map rename_term] in PHN.
 pose proof (push 2 L G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;rewrite head_limit_rename in PHC.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2 L);[|exact (use G P N Q L r k C n D E i A HE HK HL)].
 unfold raise;rewrite ArithmeticTypedReplacementSyntax.result_rename,unary_rename.
 eapply (ArithmeticJointStructuralCases.variable _ (up_parameters 2 P) (up_parameters 2 N) (up_parameters 2 Q) (up 2 L) (up 2 r) (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (up 2 a) (up 2 i) (up 2 A) (Var 1) (Var 0));
 [apply under;exact PMN|apply under;exact PMQ|apply under;exact PCB|apply under;exact PCN|apply under;exact PNE|apply under;exact PHN|
  eapply and_left;apply here|eapply and_left;eapply and_right;apply here|
  eapply and_left;do 2 eapply and_right;apply here|do 3 eapply and_right;apply here| | |].
 - apply under;exact (ArithmeticClauseAssignments.variable_bound 2 L G 1 ltac:(lia)).
 - apply under;exact (ArithmeticClauseAssignments.variable_bound 2 L G 0 ltac:(lia)).
 - eapply transitive;[|apply under;exact PHC].
   unfold head_limit,ArithmeticHereditaryProgram.query,invoke.
   apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|];do 4 (apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|]).
   apply ArithmeticStructuralCallBounds.pair_monotone;[apply under;exact (ArithmeticClauseAssignments.variable_bound 2 L G 1 ltac:(lia))|apply reflexive].
Defined.
End ArithmeticJointEnvironment.
Print Assumptions ArithmeticJointEnvironment.environment_bounded.
Print Assumptions ArithmeticJointEnvironment.witness_intro.
Print Assumptions ArithmeticJointEnvironment.variable.
