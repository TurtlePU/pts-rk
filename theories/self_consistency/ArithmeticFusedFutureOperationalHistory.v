(** Construct all intermediate rank-one worker observations directly from
    the initial successful call. No target context or auxiliary typing is
    needed at intermediate depths. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax
 ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticModelCarrier
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryCarrier ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNaturalitySetup ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax ArithmeticOffsetEnvironmentBridge ArithmeticOffsetEnvironmentCoherenceSyntax ArithmeticOffsetEnvironmentTotality
 ArithmeticTypingOffsetParameters ArithmeticFusedRankOneReplaySyntax ArithmeticFusedFutureEnvironmentStep ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureOffsetNormals ArithmeticFusedFutureOffsetEntries
 ArithmeticFusedFutureNaturality ArithmeticFusedFutureInduction ArithmeticFusedFuturePopulation.
Module ArithmeticFusedFutureOperationalHistory.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Local Abbreviation K P:=(ArithmeticWorkerConstructionSetup.source (construction P)).
Local Abbreviation h P:=(ArithmeticTypingOffsetParameters.amount (prefixes P)).
Local Abbreviation lb:=ArithmeticOffsetEnvironmentSetup.map_bound.
Local Abbreviation ms:=ArithmeticOffsetEnvironmentSyntax.mapped.
Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.environment.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation sc J k t:=(ArithmeticCheckerFacts.fact (syntax_table J) (Succ (syntax_bound J)) Scope [k;t]).
Local Abbreviation raw J u v:=(ArithmeticCheckerFacts.fact (syntax_table J) (Succ (syntax_bound J)) Shift [Zero;u;v]).
Local Abbreviation map_at P d F:=(ArithmeticOffsetEnvironmentBridge.output (maps P) d (depth P) (arity P) (env P) F).
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in getH R].
Definition start P t v:=And (initial P) (And (Le t (ceiling P)) (And (sc (target P) (arity P) t) (replaced (K P) one (depth P) (env P) t v))).
Definition box P:=Add (lb (maps P)) (worker_bound (K P)).
Definition selected P t d F y:=And (ms (maps P) d (env P) F) (And (normal (K P) (Add (depth P) d) F) (replaced (K P) one (Add (depth P) d) F t y)).
Definition result P t d:=exists_block 2 (box P) (selected (lift 2 P) (up 2 t) (up 2 d) (Var 1) (Var 0)).
Definition row P t d:=Imp (Le d (h P)) (result P t d).
Definition property P t:=row (ren Datatypes.S P) (shift_term t) (Var 0).
Lemma start_ren P t v f:rename_formula f (start P t v)=start (ren f P) (rename_term f t) (rename_term f v).
Proof. unfold start;cbn [rename_formula];rewrite initial_ren,ArithmeticCheckerFacts.fact_rename,replaced_rename;reflexivity. Qed.
Lemma sel_ren P t d F y g:rename_formula g (selected P t d F y)=selected (ren g P) (rename_term g t) (rename_term g d) (rename_term g F) (rename_term g y).
Proof. unfold selected;cbn [rename_formula];rewrite ArithmeticOffsetEnvironmentSyntax.mapped_rename,ArithmeticHereditaryNormalSyntax.environment_rename,replaced_rename;reflexivity. Qed.
Lemma sel_sub P t d F y g:subst_formula g (selected P t d F y)=selected (sub g P) (subst_term g t) (subst_term g d) (subst_term g F) (subst_term g y).
Proof. unfold selected;cbn [subst_formula];rewrite ArithmeticOffsetEnvironmentSyntax.mapped_subst,ArithmeticHereditaryNormalSyntax.environment_subst,replaced_subst;reflexivity. Qed.
Lemma result_ren P t d g:rename_formula g (result P t d)=result (ren g P) (rename_term g t) (rename_term g d).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,sel_ren,lift_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma result_sub P t d g:subst_formula g (result P t d)=result (sub g P) (subst_term g t) (subst_term g d).
Proof. unfold result;rewrite ArithmeticGroundHornSyntax.block_subst,sel_sub,lift_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma row_ren P t d g:rename_formula g (row P t d)=row (ren g P) (rename_term g t) (rename_term g d).
Proof. unfold row;cbn [rename_formula];rewrite result_ren;reflexivity. Qed.
Lemma row_sub P t d g:subst_formula g (row P t d)=row (sub g P) (subst_term g t) (subst_term g d).
Proof. unfold row;cbn [subst_formula];rewrite result_sub;reflexivity. Qed.
Lemma row_bounded P t d:bounded (row P t d).
Proof. apply bounded_imp;[constructor|apply exists_bounded,bounded_and;[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and;[apply ArithmeticHereditaryNormalSyntax.environment_bounded|apply replaced_bounded]]]. Qed.
Lemma prop_inst P t d:inst d (property P t)=row P t d.
Proof. unfold inst,property;rewrite row_sub,!instantiate_shift_term. unfold sub,ren;rewrite action_compose;replace (action _ P) with P;[reflexivity|symmetry;transitivity (action (fun t=>t) P);[apply action_ext;intro x;apply instantiate_shift_term|apply identity]]. Qed.
Lemma prop_next P t:subst_formula next_subst (property P t)=row (ren Datatypes.S P) (shift_term t) (Succ (Var 0)).
Proof. unfold property;rewrite row_sub,!ArithmeticOrderDeductions.next_shift. unfold sub,ren;rewrite action_compose;f_equal;apply action_ext;intro x;apply ArithmeticOrderDeductions.next_shift. Qed.
Definition pack G P t d F y (S:derives G (selected P t d F y)):derives G (result P t d).
Proof. unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun a=> match a with 0=>y|_=>F end)).
 - intros [|[|i]] H;cbn;try lia.
   + eapply transitive with (t:=worker_bound (K P));[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ [one;Add (depth P) d;F;t;y] 4 ltac:(getH S))|apply ArithmeticDigitBounds.extend_left].
   + eapply transitive with (t:=lb (maps P));[exact (ArithmeticOffsetEnvironmentCoherenceSyntax.map_field _ _ d (env P) F 2 ltac:(getH S))|apply ArithmeticAdditionCancellation.extend_right].
 - rewrite sel_sub,assign_params,!ArithmeticLocalAssignments.assign_up;exact S.
Defined.
Definition base G P t v (B:derives G (start P t v)):derives G (row P t Zero).
Proof. pose proof (and_left _ _ _ B) as M. pose proof (and_left _ _ _ M) as R. pose proof (and_left _ _ _ R) as F. apply imp_intro;eapply (pack _ P t Zero (env P) v).
 apply and_intro;[apply under;eapply (ArithmeticOffsetEnvironmentBridge.zero_fact _ (maps P) (depth P) (arity P) (env P));[getH F|getH M]|apply and_intro].
 - eapply ArithmeticFactTransport.transport;[|apply under;getH M];split;[apply symmetry,arithmetic,addition_zero|split;[apply eq_reflexivity|exact tt]].
 - eapply ArithmeticFactTransport.transport;[|apply under;getH B];split;[apply eq_reflexivity|split;[apply symmetry,arithmetic,addition_zero|do 3 (split;[apply eq_reflexivity|]);exact tt]].
Defined.
Definition next_scope G P t v d H (B:derives G (start P t v)) (Y:derives G (map_at P (Succ d) H)):
 derives G (scoped (K P) (Succ (Add (depth P) d)) (arity P) H).
Proof. pose proof (and_left _ _ _ B) as M. pose proof (and_left _ _ _ M) as R. pose (p:=frame P Zero Zero Zero Zero).
 assert (ST:derives G (ArithmeticFusedFutureOffsetNormals.start p)) by (unfold ArithmeticFusedFutureOffsetNormals.start;apply and_intro;[getH R|apply and_intro;[getH R|apply and_intro;getH M]]).
 pose proof (ArithmeticFusedFutureOffsetNormals.scope _ p (Succ d) H ST Y) as S. eapply ArithmeticFactTransport.transport;[|exact S];split;[apply arithmetic,addition_successor|do 2 (split;[apply eq_reflexivity|]);exact tt].
Defined.
Definition with_shift G P t v d F y H z (B:derives G (start P t v)) (BD:derives G (Le (Succ d) (h P)))
 (S:derives G (selected P t d F y)) (Y:derives G (map_at P (Succ d) H)) (Z:derives G (raw (target P) y z)):derives G (result P t (Succ d)).
Proof. pose proof (and_left _ _ _ B) as M. pose proof (and_left _ _ _ M) as R. pose proof (and_left _ _ _ R) as C.
 assert (DEP:derives G (Eq (Add (depth P) (Succ d)) (Succ (Add (depth P) d)))) by (apply arithmetic,addition_successor).
 assert (BN:derives G (Le (Succ (Add (depth P) d)) (ceiling P))) by (eapply left_equality;[exact DEP|eapply transitive with (t:=Add (depth P) (h P));[apply ArithmeticAdditionOrder.right_monotone;exact BD|getH R]]).
 assert (BH:derives G (Le H (ceiling P))) by (eapply transitive with (t:=lb (maps P));[exact (ArithmeticOffsetEnvironmentCoherenceSyntax.map_field _ _ (Succ d) (env P) H 2 ltac:(getH Y))|getH R]).
 pose proof (ArithmeticFusedFutureEnvironmentStep.restore _ (construction P) (maps P) (target P) (ceiling P) d (Add (depth P) d) (arity P) (env P) F H t y z C ltac:(getH S) ltac:(getH Y) ltac:(getH S) ltac:(getH S) (next_scope _ P t v d H B Y) Z ltac:(getH B) BN ltac:(getH R) BH ltac:(getH B)) as NX.
 eapply (pack _ P t (Succ d) H z);apply and_intro;[getH Y|apply and_intro].
 - eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ NX)];split;[apply symmetry;exact DEP|split;[apply eq_reflexivity|exact tt]].
 - eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ NX)];split;[apply eq_reflexivity|split;[apply symmetry;exact DEP|do 3 (split;[apply eq_reflexivity|]);exact tt]].
Defined.
Definition mapped G P t v d F y H (B:derives G (start P t v)) (BD:derives G (Le (Succ d) (h P)))
 (S:derives G (selected P t d F y)) (Y:derives G (map_at P (Succ d) H)):derives G (result P t (Succ d)).
Proof. pose proof (and_left _ _ _ B) as M. pose proof (and_left _ _ _ M) as R. pose proof (and_left _ _ _ R) as C.
 pose proof (ArithmeticFusedFutureEnvironmentStep.step_shift _ (construction P) (maps P) (target P) (ceiling P) d (env P) F H C ltac:(getH S) ltac:(getH Y)) as SH.
 pose proof (renaming _ _ Datatypes.S B) as PB;rewrite start_ren in PB. pose proof (renaming _ _ Datatypes.S BD) as PD.
 pose proof (renaming _ _ Datatypes.S S) as PS;rewrite sel_ren in PS. pose proof (renaming _ _ Datatypes.S Y) as PY;rewrite ArithmeticOffsetEnvironmentBridge.output_rename in PY.
 eapply ex_elim;[exact (ArithmeticFusedFutureEnvironmentStep.shifted_call _ (construction P) one (Add (depth P) d) (arity P) F H t y ltac:(getH C) ltac:(getH S) ltac:(getH S) (next_scope _ P t v d H B Y) SH)|].
 unfold shift_formula;rewrite result_ren;pose (P':=ren Datatypes.S P).
 eapply (with_shift _ P' (shift_term t) (shift_term v) (shift_term d) (shift_term F) (shift_term y) (shift_term H) (Var 0));[apply under;exact PB|apply under;exact PD|apply under;exact PS|apply under;exact PY|].
 assert (BB:derives _ (start P' (shift_term t) (shift_term v))) by (apply under;exact PB). pose proof (and_left _ _ _ BB) as MB;pose proof (and_left _ _ _ MB) as RB;pose proof (and_left _ _ _ RB) as CB.
 assert (JR:derives _ (ArithmeticFusedRankOneReplaySyntax.room (target P') (K P') (ceiling P'))) by (getH CB).
 eapply ArithmeticModelCarrier.original_fact;[getH CB|exact (ArithmeticHereditaryNaturalitySetup.completion_model _ _ (ArithmeticWorkerConstructionSetup.transport_conditions _ (construction P') ltac:(getH CB)))|exact (original_model _ (target P') ltac:(getH JR))|eapply and_right;eapply and_right;apply here].
Defined.
Definition following G P t v d F y (B:derives G (start P t v)) (BD:derives G (Le (Succ d) (h P))) (S:derives G (selected P t d F y)):derives G (result P t (Succ d)).
Proof. pose proof (and_left _ _ _ B) as M. pose proof (and_left _ _ _ M) as R. pose proof (and_left _ _ _ R) as C.
 pose proof (renaming _ _ Datatypes.S B) as PB;rewrite start_ren in PB. pose proof (renaming _ _ Datatypes.S BD) as PD. pose proof (renaming _ _ Datatypes.S S) as PS;rewrite sel_ren in PS.
 eapply ex_elim;[exact (ArithmeticOffsetEnvironmentTotality.map_total _ (maps P) (Succ d) (depth P) (arity P) (env P) ltac:(getH C)
 (transitive G (Succ d) (h P) (ArithmeticOffsetEnvironmentSetup.base_bound (maps P)) BD ltac:(getH R)) ltac:(getH M))|].
 unfold shift_formula;rewrite result_ren;eapply (mapped _ (ren Datatypes.S P) (shift_term t) (shift_term v) (shift_term d) (shift_term F) (shift_term y) (Var 0));
 [apply under;exact PB|apply under;exact PD|apply under;exact PS|eapply and_right;apply here].
Defined.
Definition advance G P t v d (B:derives G (start P t v)) (I:derives G (row P t d)):derives G (row P t (Succ d)).
Proof. pose (C:=Le (Succ d) (h P)::G). pose (W:=box P).
 pose proof (push 2 W C _ (under _ _ _ B)) as PB;unfold raise in PB;rewrite start_ren in PB.
 pose proof (push 2 W C _ (here G (Le (Succ d) (h P)))) as PD.
 apply imp_intro;eapply (eliminate 2 W);[|eapply imp_elim;[apply under;exact I|apply ArithmeticCallBounds.forget_successor,here]];unfold raise;rewrite result_ren.
 eapply (following _ (lift 2 P) (up 2 t) (up 2 v) (up 2 d) (Var 1) (Var 0));[apply under;exact PB|apply under;exact PD|apply here].
Defined.
Definition all_depths G P t v (B:derives G (start P t v)):derives G (All (property P t)).
Proof. apply induct;[apply row_bounded|rewrite prop_inst;exact (base _ _ _ _ B)|].
 pose proof (renaming _ _ Datatypes.S B) as PB;rewrite start_ren in PB. apply all_intro,imp_intro;rewrite prop_next;eapply advance;[apply under;exact PB|apply here]. Defined.
Definition cover P N:=And (ArithmeticHereditaryNaturalitySetup.conditions N)
 (And (Le (syntax_bound (K P)) (ArithmeticHereditaryNaturalitySetup.syntax_bound N)) (Le (worker_bound (K P)) (ArithmeticHereditaryNaturalitySetup.worker_bound N))).
Lemma cover_ren P N g:rename_formula g (cover P N)=cover (ren g P) (ArithmeticHereditaryNaturalitySetup.rename_parameters g N).
Proof. unfold cover;cbn [rename_formula];rewrite ArithmeticHereditaryNaturalitySetup.conditions_rename;reflexivity. Qed.
Definition export_call G P N t v r n E (M:derives G (initial P)) (C:derives G (cover P N)) (R:derives G (replaced (K P) r n E t v)):
 derives G (ArithmeticFusedFutureNaturality.run N r n E t v).
Proof. pose proof (and_left _ _ _ M) as MP. pose proof (and_left _ _ _ MP) as AC. pose proof (ArithmeticWorkerConstructionSetup.source_conditions _ (construction P) ltac:(getH AC)) as MK.
 eapply (ArithmeticHereditaryCarrier.two_model_fact G (worker_bound (K P)) (ArithmeticHereditaryNaturalitySetup.worker_bound N) (syntax_bound (K P)) (ArithmeticHereditaryNaturalitySetup.syntax_bound N)
 (syntax_table (K P)) (ArithmeticHereditaryNaturalitySetup.syntax_table N) (worker_table (K P)) (ArithmeticHereditaryNaturalitySetup.worker_table N) ArithmeticHereditaryProgram.Replace [r;n;E;t;v]);
 [getH C|getH C|exact (original_model _ _ MK)|exact (ArithmeticHereditaryNaturalitySetup.original_model _ N ltac:(getH C))|exact (worker_model _ _ MK)|exact (ArithmeticHereditaryNaturalitySetup.worker_model _ N ltac:(getH C))|exact R].
Defined.
Definition at_depth G P N t v d (B:derives G (start P t v)) (C:derives G (cover P N)) (D:derives G (Le d (h P))):
 derives G (ArithmeticFusedFutureInduction.at_depth N (maps P) one (depth P) (env P) t d).
Proof. pose proof (all_elim _ _ d (all_depths _ P t v B)) as Z;rewrite prop_inst in Z.
 pose (W:=box P). pose proof (push 2 W G _ B) as PB;unfold raise in PB;rewrite start_ren in PB.
 pose proof (push 2 W G _ C) as PC;unfold raise in PC;rewrite cover_ren in PC.
 eapply (eliminate 2 W);[|exact (imp_elim _ _ _ Z D)];unfold raise;rewrite ArithmeticFusedFutureInduction.at_ren.
 eapply (ArithmeticFusedFuturePopulation.pack _ (ArithmeticHereditaryNaturalitySetup.up_parameters 2 N) (maps (lift 2 P)) one (depth (lift 2 P)) (env (lift 2 P)) (up 2 t) (up 2 d) (Var 1) (Var 0));
 [eapply and_left;apply here|eapply (export_call _ (lift 2 P));[apply under;getH PB|apply under;exact PC|eapply and_right;eapply and_right;apply here]].
Defined.
Definition available G P N t v (B:derives G (start P t v)) (C:derives G (cover P N)):
 derives G (ArithmeticFusedFutureInduction.available N (maps P) (h P) one (depth P) (env P) t).
Proof. pose proof (renaming _ _ Datatypes.S B) as PB;rewrite start_ren in PB. pose proof (renaming _ _ Datatypes.S C) as PC;rewrite cover_ren in PC.
 apply all_intro,imp_intro;eapply (at_depth _ (ren Datatypes.S P) (ArithmeticHereditaryNaturalitySetup.rename_parameters Datatypes.S N) (shift_term t) (shift_term v) (Var 0));
 [apply under;exact PB|apply under;exact PC|apply here]. Defined.
End ArithmeticFusedFutureOperationalHistory.
Print Assumptions ArithmeticFusedFutureOperationalHistory.all_depths.
Print Assumptions ArithmeticFusedFutureOperationalHistory.available.
