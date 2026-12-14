(** A returned closure stores only finite logical model parameters, the
    ORIGINAL source context/body/grades and the actual appended environment.
    Construction setups and their auxiliary table-selector functions are
    not part of this object-language certificate. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypingOffsetParameters ArithmeticFusedClosureEnvironment
 ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax
 ArithmeticFusedCapturedOrigin ArithmeticFusedZeroSortedResult ArithmeticArgumentPruning.
Module ArithmeticFusedRetainedClosure.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation sort:=(ArithmeticCheckerProgram.unary TSort).
Definition inputs O K J P Q m q k C n D E t B b bv r:=And (conditions O) (And (conditions K) (And (conditions J)
 (And (Le (syntax_bound O) (syntax_bound J))
 (And (ArithmeticFusedClosureEnvironment.state_index_at O P Q K m q k C n D E)
 (And (ArithmeticTypedEnvironmentSyntax.typing O k C t B)
 (And (ArithmeticHereditaryNormalSyntax.normal O k t)
 (And (ArithmeticTypedEnvironmentSyntax.typing O k C B (sort b))
 (And (ArithmeticCheckerFacts.fact (syntax_table O) (Succ (syntax_bound O)) ArithmeticCheckerProgram.Natural [b;bv])
 (Le bv r))))))))).
Definition closure O K P Q m q k C n D E t B r:=And
 (ArithmeticFusedClosureEnvironment.state_index_at O P Q K m q k C n D E)
 (And (ArithmeticTypedEnvironmentSyntax.typing O k C t B)
 (And (ArithmeticHereditaryNormalSyntax.normal O k t) (ArithmeticFusedCapturedOrigin.proper O k C t B r))).
Definition point O K J P Q m q k C n D E t B b r u V:=And
 (ArithmeticFusedZeroSortedResult.point J K k C n D E t B b u V)
 (And (ArithmeticTypedEnvironmentSyntax.classified J r n D V)
 (Imp (ArithmeticTypedEnvironmentSyntax.lambda u) (closure O K P Q m q k C n D E t B r))).
Definition result O K J P Q m q L k C n D E t B b r:=exists_block 2 L
 (point (up_parameters 2 O) (up_parameters 2 K) (up_parameters 2 J)
 (ArithmeticTypingOffsetParameters.up_parameters 2 P) (ArithmeticTypingOffsetParameters.up_parameters 2 Q)
 (up 2 m) (up 2 q) (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (up 2 t) (up 2 B) (up 2 b) (up 2 r) (Var 1) (Var 0)).
Lemma inputs_ren O K J P Q m q k C n D E t B b bv r f:rename_formula f (inputs O K J P Q m q k C n D E t B b bv r)=
 inputs (rename_parameters f O) (rename_parameters f K) (rename_parameters f J)
 (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q)
 (rename_term f m) (rename_term f q) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E)
 (rename_term f t) (rename_term f B) (rename_term f b) (rename_term f bv) (rename_term f r).
Proof. unfold inputs;cbn [rename_formula];rewrite !conditions_rename,ArithmeticFusedClosureEnvironment.state_index_at_ren,
 !ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticHereditaryNormalSyntax.normal_rename,
 ArithmeticCheckerFacts.fact_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma closure_ren O K P Q m q k C n D E t B r f:rename_formula f (closure O K P Q m q k C n D E t B r)=
 closure (rename_parameters f O) (rename_parameters f K)
 (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q)
 (rename_term f m) (rename_term f q) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E)
 (rename_term f t) (rename_term f B) (rename_term f r).
Proof. unfold closure;cbn [rename_formula];rewrite ArithmeticFusedClosureEnvironment.state_index_at_ren,
 ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticFusedCapturedOrigin.proper_ren;reflexivity. Qed.
Lemma closure_sub O K P Q m q k C n D E t B r f:subst_formula f (closure O K P Q m q k C n D E t B r)=closure
 (subst_parameters f O) (subst_parameters f K) (ArithmeticTypingOffsetParameters.subst_parameters f P)
 (ArithmeticTypingOffsetParameters.subst_parameters f Q) (subst_term f m) (subst_term f q) (subst_term f k) (subst_term f C)
 (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f t) (subst_term f B) (subst_term f r).
Proof. unfold closure;cbn [subst_formula];rewrite ArithmeticFusedClosureEnvironment.state_index_at_sub,
 ArithmeticTypedEnvironmentSyntax.typing_subst,ArithmeticHereditaryNormalSyntax.normal_subst,ArithmeticFusedCapturedOrigin.proper_sub;reflexivity. Qed.
Lemma closure_bounded O K P Q m q k C n D E t B r:bounded (closure O K P Q m q k C n D E t B r).
Proof. unfold closure;apply bounded_and;[apply ArithmeticFusedClosureEnvironment.state_index_at_bounded|apply bounded_and;
 [apply ArithmeticTypedEnvironmentSyntax.typing_bounded|apply bounded_and;
 [apply ArithmeticHereditaryNormalSyntax.normal_bounded|apply ArithmeticFusedCapturedOrigin.proper_bounded]]]. Qed.
Lemma point_ren O K J P Q m q k C n D E t B b r u V f:rename_formula f (point O K J P Q m q k C n D E t B b r u V)=point
 (rename_parameters f O) (rename_parameters f K) (rename_parameters f J) (ArithmeticTypingOffsetParameters.rename_parameters f P)
 (ArithmeticTypingOffsetParameters.rename_parameters f Q) (rename_term f m) (rename_term f q) (rename_term f k) (rename_term f C)
 (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f t) (rename_term f B) (rename_term f b) (rename_term f r)
 (rename_term f u) (rename_term f V).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticFusedZeroSortedResult.point_ren,
 ArithmeticTypedEnvironmentSyntax.classified_rename,ArithmeticTypedEnvironmentSyntax.lambda_rename,closure_ren;reflexivity. Qed.
Lemma point_sub O K J P Q m q k C n D E t B b r u V f:subst_formula f (point O K J P Q m q k C n D E t B b r u V)=point
 (subst_parameters f O) (subst_parameters f K) (subst_parameters f J) (ArithmeticTypingOffsetParameters.subst_parameters f P)
 (ArithmeticTypingOffsetParameters.subst_parameters f Q) (subst_term f m) (subst_term f q) (subst_term f k) (subst_term f C)
 (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f t) (subst_term f B) (subst_term f b) (subst_term f r)
 (subst_term f u) (subst_term f V).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticFusedZeroSortedResult.point_sub,
 ArithmeticTypedEnvironmentSyntax.classified_subst,ArithmeticTypedEnvironmentSyntax.lambda_subst,closure_sub;reflexivity. Qed.
Lemma point_bounded O K J P Q m q k C n D E t B b r u V:bounded (point O K J P Q m q k C n D E t B b r u V).
Proof. unfold point;apply bounded_and;[apply ArithmeticFusedZeroSortedResult.point_bounded|apply bounded_and;
 [apply ArithmeticTypedEnvironmentSyntax.classified_bounded|apply bounded_imp;
 [apply ArithmeticTypedEnvironmentSyntax.lambda_bounded|apply closure_bounded]]]. Qed.
Lemma result_ren O K J P Q m q L k C n D E t B b r f:rename_formula f (result O K J P Q m q L k C n D E t B b r)=result
 (rename_parameters f O) (rename_parameters f K) (rename_parameters f J) (ArithmeticTypingOffsetParameters.rename_parameters f P)
 (ArithmeticTypingOffsetParameters.rename_parameters f Q) (rename_term f m) (rename_term f q) (rename_term f L) (rename_term f k) (rename_term f C)
 (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f t) (rename_term f B) (rename_term f b) (rename_term f r).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,!up_parameters_rename,
 !ArithmeticTypingOffsetParameters.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma result_sub O K J P Q m q L k C n D E t B b r f:subst_formula f (result O K J P Q m q L k C n D E t B b r)=result
 (subst_parameters f O) (subst_parameters f K) (subst_parameters f J) (ArithmeticTypingOffsetParameters.subst_parameters f P)
 (ArithmeticTypingOffsetParameters.subst_parameters f Q) (subst_term f m) (subst_term f q) (subst_term f L) (subst_term f k) (subst_term f C)
 (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f t) (subst_term f B) (subst_term f b) (subst_term f r).
Proof. unfold result;rewrite ArithmeticGroundHornSyntax.block_subst,point_sub,!up_parameters_subst,
 !ArithmeticTypingOffsetParameters.up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma result_bounded O K J P Q m q L k C n D E t B b r:bounded (result O K J P Q m q L k C n D E t B b r).
Proof. apply exists_bounded,point_bounded. Qed.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition point_build G O K J P Q m q k C n D E t B b bv r u V
 (IN:derives G (inputs O K J P Q m q k C n D E t B b bv r))
 (OUT:derives G (ArithmeticFusedZeroSortedResult.point J K k C n D E t B b u V)):
 derives G (point O K J P Q m q k C n D E t B b r u V).
Proof.
 assert (MO:derives G (conditions O)) by (field IN).
 assert (MK:derives G (conditions K)) by (field IN).
 assert (MJ:derives G (conditions J)) by (field IN).
 assert (HE:derives G (ArithmeticFusedClosureEnvironment.state_index_at O P Q K m q k C n D E)) by (field IN).
 assert (NAT:derives G (ArithmeticCheckerFacts.fact (syntax_table O) (Succ (syntax_bound O)) ArithmeticCheckerProgram.Natural [b;bv])) by (field IN).
 assert (CL:derives G (ArithmeticTypedEnvironmentSyntax.classified O r k C B)).
 { eapply ArithmeticTypedEnvironment.class_intro;[exact NAT|field IN|field IN]. }
 assert (NJ:derives G (ArithmeticCheckerFacts.fact (syntax_table J) (Succ (syntax_bound J)) ArithmeticCheckerProgram.Natural [b;bv])).
 { eapply ArithmeticModelCarrier.original_fact;[field IN|exact (original_model _ _ MO)|exact (original_model _ _ MJ)|exact NAT]. }
 apply and_intro;[exact OUT|apply and_intro].
 - eapply ArithmeticTypedEnvironment.class_intro;[exact NJ|field IN|eapply and_left;eapply and_right;exact OUT].
 - apply imp_intro;apply and_intro;[apply under;exact HE|apply and_intro;[apply under;field IN|apply and_intro;[apply under;field IN|]]].
   eapply (ArithmeticFusedCapturedOrigin.from_worker _ O K k C n E t B r u);
   [apply under;exact MO|apply under;exact MK|apply under;field IN|apply under;field IN|apply under;exact CL|
    apply under;eapply and_left;eapply and_left;eapply and_right;exact HE|
    apply under;eapply and_right;eapply and_right;exact HE|
    apply under;eapply and_left;eapply and_left;exact OUT|apply here].
Defined.
Definition build G O K J P Q m q L k C n D E t B b bv r
 (IN:derives G (inputs O K J P Q m q k C n D E t B b bv r))
 (OUT:derives G (ArithmeticFusedZeroSortedResult.result J K L k C n D E t B b)):
 derives G (result O K J P Q m q L k C n D E t B b r).
Proof.
 pose proof (push 2 L G _ IN) as PI;unfold raise in PI;rewrite inputs_ren in PI.
 unfold result;eapply ArithmeticBoundedBlockMapping.map_block;[|exact OUT].
 eapply (point_build _ (up_parameters 2 O) (up_parameters 2 K) (up_parameters 2 J)
 (ArithmeticTypingOffsetParameters.up_parameters 2 P) (ArithmeticTypingOffsetParameters.up_parameters 2 Q)
 (up 2 m) (up 2 q) (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (up 2 t) (up 2 B) (up 2 b) (up 2 bv) (up 2 r) (Var 1) (Var 0));
 [apply under;exact PI|apply here].
Defined.
End ArithmeticFusedRetainedClosure.
Print Assumptions ArithmeticFusedRetainedClosure.build.
