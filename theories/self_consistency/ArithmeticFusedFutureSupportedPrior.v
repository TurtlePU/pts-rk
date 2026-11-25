(** Subject induction restricted to a supported source environment. A row
    ranges over the base and its actual mapped typed prefixes only; it has
    no obligation for an arbitrary unrelated target substitution. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticFormulaSubstitution ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticOffsetEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetSetup ArithmeticWorkerConstructionSetup ArithmeticFusedFutureEnvironmentStep ArithmeticFusedRankOneReplaySyntax ArithmeticOffsetSubstitutionSetup ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentCoherenceSyntax ArithmeticOffsetEnvironmentBridge ArithmeticFixedOriginInterpretation
 ArithmeticFusedEnvironmentWidth ArithmeticFusedWorkerRow ArithmeticFusedFutureTyping ArithmeticFusedFutureSibling ArithmeticFusedFutureWorldEnvironment.
Module ArithmeticFusedFutureSupportedPrior.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticFormulaSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticOffsetEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation pt:=ArithmeticFusedWorkerRow.point.
Local Abbreviation cap P:=(ArithmeticFusedEnvironmentWidth.limit (ceiling P)).
Local Abbreviation h P:=(ArithmeticTypingOffsetParameters.amount (prefixes P)).
Local Abbreviation seed P:=(ArithmeticFixedOriginInterpretation.seed (prefixes P)).
Local Abbreviation lb P:=(ArithmeticOffsetEnvironmentSetup.map_bound (maps P)).
Local Abbreviation world P d X:=(ArithmeticFusedFutureSibling.world (prefixes P) (depth P) (context P) d X).
Local Abbreviation obs P d F:=(ArithmeticOffsetEnvironmentBridge.output (maps P) d (depth P) (arity P) (env P) F).
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in getH R].
Definition box P I:=Add (normal_bound (source P)) (Add I (Add (h P) (Add (seed P) (lb P)))).
Definition base P I B t A L:=pt (source P) (target P) I B one (arity P) (domain P) (depth P) (context P) (env P) t A L.
Definition in_world P I B t A d X F:=Imp (world P d X) (Imp (obs P d F)
 (pt (source P) (target P) I B one (arity P) (domain P) (Add (depth P) d) X F t A (cap P))).
Definition leaves P I B t:=alls 2 (box P I) (base (lift 2 P) (up 2 I) (up 2 B) (up 2 t) (Var 1) (Var 0)).
Definition shifts P I B t:=alls 4 (box P I) (in_world (lift 4 P) (up 4 I) (up 4 B) (up 4 t) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition contextual P:=And (ArithmeticCheckerFacts.fact (syntax_table (source P)) (Succ (syntax_bound (source P))) ArithmeticCheckerProgram.Context [arity P;domain P])
 (And (ArithmeticOffsetEnvironmentSyntax.source_scoped (maps P) (depth P) (arity P) (env P)) (ArithmeticHereditaryNormalSyntax.environment (ArithmeticWorkerConstructionSetup.source (construction P)) (depth P) (env P))).
Lemma contextual_ren P g:rename_formula g (contextual P)=contextual (ren g P).
Proof. unfold contextual;cbn [rename_formula];rewrite ArithmeticCheckerFacts.fact_rename,ArithmeticOffsetEnvironmentSyntax.source_scoped_rename,ArithmeticHereditaryNormalSyntax.environment_rename;reflexivity. Qed.
Definition row P I B t:=Imp (contextual P) (Imp (entries P) (And (leaves P I B t) (shifts P I B t))).
Definition property P I B:=row (ren Datatypes.S P) (shift_term I) (shift_term B) (Var 0).
Definition prior P I B parent:=ArithmeticInductionSyntax.before (property P I B) parent.
Lemma box_ren P I f:rename_term f (box P I)=box (ren f P) (rename_term f I).
Proof. unfold box;cbn [rename_term];rewrite ArithmeticFixedOriginInterpretation.seed_rename;reflexivity. Qed.
Lemma base_ren P I B t A L g:rename_formula g (base P I B t A L)=base (ren g P) (rename_term g I) (rename_term g B) (rename_term g t) (rename_term g A) (rename_term g L).
Proof. unfold base;rewrite ArithmeticFusedWorkerRow.point_rename;reflexivity. Qed.
Lemma base_sub P I B t A L g:subst_formula g (base P I B t A L)=base (sub g P) (subst_term g I) (subst_term g B) (subst_term g t) (subst_term g A) (subst_term g L).
Proof. unfold base;rewrite ArithmeticFusedWorkerRow.point_subst;reflexivity. Qed.
Lemma world_ren P I B t A d X F g:rename_formula g (in_world P I B t A d X F)=in_world (ren g P) (rename_term g I) (rename_term g B) (rename_term g t) (rename_term g A) (rename_term g d) (rename_term g X) (rename_term g F).
Proof. unfold in_world;cbn [rename_formula];rewrite ArithmeticFusedFutureSibling.world_ren,ArithmeticOffsetEnvironmentBridge.output_rename,ArithmeticFusedWorkerRow.point_rename,ArithmeticFusedEnvironmentWidth.limit_ren;reflexivity. Qed.
Lemma world_sub P I B t A d X F g:subst_formula g (in_world P I B t A d X F)=in_world (sub g P) (subst_term g I) (subst_term g B) (subst_term g t) (subst_term g A) (subst_term g d) (subst_term g X) (subst_term g F).
Proof. unfold in_world,world,ArithmeticFusedFutureSibling.world;cbn [subst_formula];rewrite ArithmeticTypedOffsetPrefix.state_subst,ArithmeticOffsetEnvironmentBridge.output_subst,ArithmeticFusedWorkerRow.point_subst,ArithmeticFusedEnvironmentWidth.limit_sub;reflexivity. Qed.
Lemma leaves_ren P I B t g:rename_formula g (leaves P I B t)=leaves (ren g P) (rename_term g I) (rename_term g B) (rename_term g t).
Proof. unfold leaves;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,base_ren,lift_ren,!ArithmeticBoundedClauseSyntax.up_rename,box_ren;reflexivity. Qed.
Lemma shifts_ren P I B t g:rename_formula g (shifts P I B t)=shifts (ren g P) (rename_term g I) (rename_term g B) (rename_term g t).
Proof. unfold shifts;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,world_ren,lift_ren,!ArithmeticBoundedClauseSyntax.up_rename,box_ren;reflexivity. Qed.
Lemma row_ren P I B t g:rename_formula g (row P I B t)=row (ren g P) (rename_term g I) (rename_term g B) (rename_term g t).
Proof. unfold row;cbn [rename_formula];rewrite contextual_ren,entries_ren,leaves_ren,shifts_ren;reflexivity. Qed.
Lemma prior_ren P I B parent g:rename_formula g (prior P I B parent)=prior (ren g P) (rename_term g I) (rename_term g B) (rename_term g parent).
Proof. unfold prior;rewrite ArithmeticInductionSyntax.before_rename;unfold property;rewrite row_ren,!rename_shift.
 change (ren (lift_rename g) (ren Datatypes.S P)) with (ren (ArithmeticClauseRenaming.lift_many 1 g) (lift 1 P));rewrite lift_ren;reflexivity. Qed.
Lemma leaves_inst P I B s t:inst t (leaves (ren Datatypes.S P) (shift_term I) (shift_term B) s)=leaves P I B (subst_term (replace_zero t) s).
Proof. unfold inst,leaves;rewrite ArithmeticUniversalBlocks.block_subst,base_sub,lift_sub,!ArithmeticGroundHornSyntax.lifted_up,!instantiate_shift_term.
 assert (id:sub (replace_zero t) (ren Datatypes.S P)=P) by (unfold sub,ren;rewrite action_compose;transitivity (action (fun t=>t) P);[apply action_ext;intro x;apply instantiate_shift_term|apply identity]).
 rewrite id. change (box (ren Datatypes.S P) (shift_term I)) with (rename_term Datatypes.S (box P I)).
 rewrite instantiate_shift_term;reflexivity. Qed.
Lemma shifts_inst P I B s t:inst t (shifts (ren Datatypes.S P) (shift_term I) (shift_term B) s)=shifts P I B (subst_term (replace_zero t) s).
Proof. unfold inst,shifts;rewrite ArithmeticUniversalBlocks.block_subst,world_sub,lift_sub,!ArithmeticGroundHornSyntax.lifted_up,!instantiate_shift_term.
 assert (id:sub (replace_zero t) (ren Datatypes.S P)=P) by (unfold sub,ren;rewrite action_compose;transitivity (action (fun t=>t) P);[apply action_ext;intro x;apply instantiate_shift_term|apply identity]).
 rewrite id. change (box (ren Datatypes.S P) (shift_term I)) with (rename_term Datatypes.S (box P I)).
 rewrite instantiate_shift_term;reflexivity. Qed.
Lemma shift_inst A t:subst_formula (replace_zero t) (rename_formula Datatypes.S A)=A.
Proof. rewrite ArithmeticFormulaSubstitution.subst_rename_formula;apply ArithmeticFormulaSubstitution.subst_formula_identity. Qed.
Lemma prop_inst P I B t:inst t (property P I B)=row P I B t.
Proof. unfold property,row;rewrite <- (contextual_ren P Datatypes.S),<- (entries_ren P Datatypes.S).
 unfold inst;cbn [subst_formula];rewrite !shift_inst. f_equal;f_equal;f_equal;[apply leaves_inst|apply shifts_inst]. Qed.
Lemma row_bounded P I B t:bounded (row P I B t).
Proof. apply bounded_imp;[|apply bounded_imp;[|apply bounded_and;[apply alls_bounded,ArithmeticFusedWorkerRow.point_bounded|apply alls_bounded,bounded_imp;[|apply bounded_imp;[apply ArithmeticOffsetEnvironmentBridge.output_bounded|apply ArithmeticFusedWorkerRow.point_bounded]]]]].
 - unfold contextual;apply bounded_and;[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and;[apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticHereditaryNormalSyntax.environment_bounded]].
 - apply alls_bounded,bounded_imp;[constructor|apply bounded_imp;[apply lookup_bounded|apply exists_bounded]]. unfold value;do 2 (apply bounded_and;[first [apply get_bounded|apply replaced_bounded]|]);apply bounded_and;[apply bounded_imp;[apply lambda_bounded|apply classified_bounded]|apply bounded_and;[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and;[apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticFusedFutureTyping.all_bounded]]].
 - unfold world,ArithmeticFusedFutureSibling.world;apply bounded_and;[constructor|apply bounded_and;[constructor|apply ArithmeticTypedOffsetPrefix.state_bounded]].
Qed.
Definition earlier G P I B parent t (M:derives G (initial P)) (E:derives G (entries P)) (H:derives G (prior P I B parent)) (LT:derives G (Le (Succ t) parent)):
 derives G (And (leaves P I B t) (shifts P I B t)).
Proof. pose proof (ArithmeticPrefixRules.use_row _ _ _ _ H LT) as R;rewrite prop_inst in R;exact (imp_elim _ _ _ (imp_elim _ _ _ R (and_right _ _ _ M)) E). Defined.
Definition at_base G P I B parent t A L (M:derives G (initial P)) (E:derives G (entries P)) (H:derives G (prior P I B parent)) (LT:derives G (Le (Succ t) parent))
 (T:derives G (typing (source P) (arity P) (domain P) t A)) (L0:derives G (Le L I)):derives G (base P I B t A L).
Proof. pose (a:=fun i=>match i with 0=>L|_=>A end).
 assert (BB:forall i,i<2->derives G (Le (a i) (box P I))) by (intros [|[|i]] Hi;cbn [a];try lia;
 [eapply transitive;[exact L0|unfold box;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]]|
 eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [arity P;domain P;t;A] 3 T)|apply ArithmeticAdditionCancellation.extend_right]]).
 pose proof (ArithmeticUniversalBlocks.assigned 2 G _ _ _ BB (and_left _ _ _ (earlier _ P I B parent t M E H LT))) as Q.
 rewrite base_sub,assign_params,!ArithmeticLocalAssignments.assign_up in Q;exact Q.
Defined.
Definition at_world G P I B parent t A d X F (M:derives G (initial P)) (E:derives G (entries P)) (H:derives G (prior P I B parent)) (LT:derives G (Le (Succ t) parent))
 (T:derives G (typing (source P) (arity P) (domain P) t A)) (W:derives G (world P d X)) (Y:derives G (obs P d F)):
 derives G (pt (source P) (target P) I B one (arity P) (domain P) (Add (depth P) d) X F t A (cap P)).
Proof. pose (a:=fun i=>match i with 0=>F|1=>X|2=>d|_=>A end).
 assert (BB:forall i,i<4->derives G (Le (a i) (box P I))).
 { intros [|[|[|[|i]]]] Hi;cbn [a];try lia;unfold box.
   - eapply transitive;[exact (ArithmeticOffsetEnvironmentCoherenceSyntax.map_field _ _ d (env P) F 2 ltac:(getH Y))|do 3 (eapply transitive;[apply ArithmeticDigitBounds.extend_left|]);apply ArithmeticDigitBounds.extend_left].
   - eapply transitive with (t:=seed P);[getH W|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|do 2 (eapply transitive;[apply ArithmeticDigitBounds.extend_left|]);apply ArithmeticDigitBounds.extend_left]].
   - eapply transitive with (t:=h P);[getH W|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;apply ArithmeticDigitBounds.extend_left]].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [arity P;domain P;t;A] 3 T)|apply ArithmeticAdditionCancellation.extend_right]. }
 pose proof (ArithmeticUniversalBlocks.assigned 4 G _ _ _ BB (and_right _ _ _ (earlier _ P I B parent t M E H LT))) as Q.
 rewrite world_sub,assign_params,!ArithmeticLocalAssignments.assign_up in Q;exact (imp_elim _ _ _ (imp_elim _ _ _ Q W) Y).
Defined.
End ArithmeticFusedFutureSupportedPrior.
Print Assumptions ArithmeticFusedFutureSupportedPrior.at_world.
