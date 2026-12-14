(** Every successful hereditary replacement preserves the cap on original
    sort payloads. The proof performs bounded EA induction on the worker
    rank, then on the source code, and recovers both sibling supports at beta. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticPrefixRules ArithmeticStrongInduction ArithmeticInductionSyntax
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticHereditaryProgram
 ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticRelativeHornArguments ArithmeticRelativeHornCases ArithmeticRelativeHornSyntax
 ArithmeticFactTransport ArithmeticCallBounds ArithmeticRawReplacementProgram ArithmeticEnvironmentNodesSetup ArithmeticEnvironmentNodesPreservation
 ArithmeticBoundedTermNodes ArithmeticSharedEnvironmentAgreement ArithmeticWorkerBodyZeroProjection ArithmeticWorkerBodyIdentityCounts
 ArithmeticWorkerBodySortSetup ArithmeticWorkerBodySortApply ArithmeticWorkerBodySortWorkerSyntax ArithmeticInvariantLookup.
Module ArithmeticWorkerBodySortPreservation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticWorkerBodySortSetup.ArithmeticWorkerBodySortSetup ArithmeticWorkerBodySortWorkerSyntax.ArithmeticWorkerBodySortWorkerSyntax.

Definition recurse G P H b t a n E u r (I:derives G (ArithmeticInductionSyntax.before (property P H b) t))
 (aT:derives G (Le (Succ a) t)) (B:derives G (entry P a)) (L:derives G (listed P E))
 (R:derives G (Eq r b)) (F:derives G (ArithmeticHereditaryFacts.fact H (Succ (worker_bound P)) Replace [r;n;E;a;u])) :
 derives G (entry P u).
Proof. eapply use;[exact (child _ _ _ _ _ _ I aT)| |exact B|exact L].
 eapply ArithmeticFactTransport.transport;[|exact F]. split;[exact R|repeat (split;[apply eq_reflexivity|]);exact tt]. Defined.

Ltac at_clause h w ctx M MB MW I B L V :=
 pose proof (push h w ctx _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM;
 pose proof (push h w ctx _ MB) as PN;unfold raise in PN;rewrite ArithmeticInductionSyntax.before_rename,ranks_rename in PN;
 pose proof (push h w ctx _ MW) as PW;unfold raise in PW;rewrite worker_rename in PW;
 pose proof (push h w ctx _ I) as PI;unfold raise in PI;rewrite ArithmeticInductionSyntax.before_rename,property_rename in PI;
 pose proof (push h w ctx _ B) as PB;unfold raise in PB;rewrite entry_rename in PB;
 pose proof (push h w ctx _ L) as PL;unfold raise in PL;rewrite listed_rename in PL;
 pose proof (push h w ctx _ V) as PV;unfold raise in PV;cbn [rename_formula] in PV;
 unfold branch,raise;rewrite entry_rename.
Ltac args_at r args input ER EE ET EU :=
 ArithmeticWorkerBodyZeroProjection.argument_at r Replace args input 0 ER;
 ArithmeticWorkerBodyZeroProjection.argument_at r Replace args input 2 EE;
 ArithmeticWorkerBodyZeroProjection.argument_at r Replace args input 3 ET;
 ArithmeticWorkerBodyZeroProjection.argument_at r Replace args input 4 EU.
Definition point_step G P H b n E t u (M:derives G (conditions P)) (MB:derives G (ArithmeticInductionSyntax.before (ranks P H) b))
 (MW:derives G (worker P H)) (I:derives G (ArithmeticInductionSyntax.before (property P H b) t)) (F:derives G (worker_fact P H b n E t u))
 (B:derives G (entry P t)) (L:derives G (listed P E)) : derives G (entry P u).
Proof.
 pose proof (ArithmeticHereditaryConstructors.recursive_field G _ H Replace [b;n;E;t;u] 4 F) as V;cbn [nth] in V.
 eapply (ArithmeticHereditaryFacts.cases _ Replace (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) H (Succ (worker_bound P)) [b;n;E;t;u]);[|exact MW|exact F].
 split;[|].
 { at_clause 4 (worker_bound P) G M MB MW I B L V.
   args_at replace_sort [Var 0;Var 1;Var 2;unary TSort (Var 3);unary TSort (Var 3)] [b;n;E;t;u] ER EE ET EU.
   eapply entry_equal;[exact EU|].
   eapply entry_equal;[apply symmetry;exact ET|relax PB]. }
 split;[|].
 { at_clause 6 (worker_bound P) G M MB MW I B L V.
   args_at replace_variable [Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5] [b;n;E;t;u] ER EE ET EU.
   eapply entry_equal;[exact EU|].
   ArithmeticWorkerBodyZeroProjection.recursive_at replace_variable 0 EnvGet [Var 2;Var 4;Var 5] get.
   eapply ArithmeticInvariantLookup.lookup_entry;[relax PW|exact (list_model _ _ (under _ _ _ PM))| |exact get].
   eapply (listed_equal _ (up_parameters 6 P));[apply symmetry;exact EE|relax PL]. }
 split;[|].
 { at_clause 8 (worker_bound P) G M MB MW I B L V.
   args_at (replace_binder TPi) [Var 0;Var 1;Var 2;binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)] [b;n;E;t;u] ER EE ET EU.
   eapply entry_equal;[exact EU|].
   ArithmeticWorkerBodyZeroProjection.recursive_at (replace_binder TPi) 0 Replace [Var 0;Var 1;Var 2;Var 3;Var 5] first_child.
   ArithmeticWorkerBodyZeroProjection.recursive_at (replace_binder TPi) 1 EnvShift [Var 2;Var 7] shift.
   ArithmeticWorkerBodyZeroProjection.recursive_at (replace_binder TPi) 2 Replace [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6] second_child.
   match goal with |-derives ?J _=>assert (src:derives J (entry (up_parameters 8 P) (binary (ArithmeticBinaryConstructors.tag ArithmeticBinaryConstructors.PiNode) (Var 3) (Var 4)))) by
   (eapply entry_equal;[apply symmetry;exact ET|relax PB]) end.
   pose proof (ArithmeticWorkerBodySortApply.fields _ _ ArithmeticBinaryConstructors.PiNode _ _ (under _ _ _ PM) src) as children.
   eapply (ArithmeticWorkerBodySortApply.node _ (up_parameters 8 P) ArithmeticBinaryConstructors.PiNode);
   [relax PM|eapply left_equality;[apply symmetry;exact EU|relax PV]| |].
   - eapply recurse;[relax PI|eapply right_equality;[exact ET|apply ArithmeticBinaryConstructors.first_bound]|eapply and_left;exact children| |exact ER|exact first_child].
     eapply listed_equal;[apply symmetry;exact EE|relax PL].
   - eapply recurse;[relax PI|eapply right_equality;[exact ET|apply ArithmeticBinaryConstructors.second_bound]|eapply and_right;exact children| |exact ER|exact second_child].
     eapply (lift _ (up_parameters 8 P) (up 8 H) (Var 2) (Var 7));[relax PM|relax PW|eapply listed_equal;[apply symmetry;exact EE|relax PL]|exact shift|].
     exact (ArithmeticHereditaryConstructors.recursive_field _ _ _ Replace [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6] 2 second_child).
 }
 split;[|].
 { at_clause 8 (worker_bound P) G M MB MW I B L V.
   args_at (replace_binder TLam) [Var 0;Var 1;Var 2;binary TLam (Var 3) (Var 4);binary TLam (Var 5) (Var 6)] [b;n;E;t;u] ER EE ET EU.
   eapply entry_equal;[exact EU|].
   ArithmeticWorkerBodyZeroProjection.recursive_at (replace_binder TLam) 0 Replace [Var 0;Var 1;Var 2;Var 3;Var 5] first_child.
   ArithmeticWorkerBodyZeroProjection.recursive_at (replace_binder TLam) 1 EnvShift [Var 2;Var 7] shift.
   ArithmeticWorkerBodyZeroProjection.recursive_at (replace_binder TLam) 2 Replace [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6] second_child.
   match goal with |-derives ?J _=>assert (src:derives J (entry (up_parameters 8 P) (binary (ArithmeticBinaryConstructors.tag ArithmeticBinaryConstructors.LamNode) (Var 3) (Var 4)))) by
   (eapply entry_equal;[apply symmetry;exact ET|relax PB]) end.
   pose proof (ArithmeticWorkerBodySortApply.fields _ _ ArithmeticBinaryConstructors.LamNode _ _ (under _ _ _ PM) src) as children.
   eapply (ArithmeticWorkerBodySortApply.node _ (up_parameters 8 P) ArithmeticBinaryConstructors.LamNode);
   [relax PM|eapply left_equality;[apply symmetry;exact EU|relax PV]| |].
   - eapply recurse;[relax PI|eapply right_equality;[exact ET|apply ArithmeticBinaryConstructors.first_bound]|eapply and_left;exact children| |exact ER|exact first_child].
     eapply listed_equal;[apply symmetry;exact EE|relax PL].
   - eapply recurse;[relax PI|eapply right_equality;[exact ET|apply ArithmeticBinaryConstructors.second_bound]|eapply and_right;exact children| |exact ER|exact second_child].
     eapply (lift _ (up_parameters 8 P) (up 8 H) (Var 2) (Var 7));[relax PM|relax PW|eapply listed_equal;[apply symmetry;exact EE|relax PL]|exact shift|].
     exact (ArithmeticHereditaryConstructors.recursive_field _ _ _ Replace [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6] 2 second_child).
 }
 split;[|].
 { at_clause 8 (worker_bound P) G M MB MW I B L V.
   args_at replace_application [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [b;n;E;t;u] ER EE ET EU.
   eapply entry_equal;[exact EU|].
   ArithmeticWorkerBodyZeroProjection.recursive_at replace_application 0 Replace [Var 0;Var 1;Var 2;Var 3;Var 5] first_child.
   ArithmeticWorkerBodyZeroProjection.recursive_at replace_application 1 Replace [Var 0;Var 1;Var 2;Var 4;Var 6] second_child.
   ArithmeticWorkerBodyZeroProjection.recursive_at replace_application 2 Apply [Var 0;Var 1;Var 5;Var 6;Var 7] application.
   match goal with |-derives ?J _=>assert (src:derives J (entry (up_parameters 8 P) (binary (ArithmeticBinaryConstructors.tag ArithmeticBinaryConstructors.AppNode) (Var 3) (Var 4)))) by
   (eapply entry_equal;[apply symmetry;exact ET|relax PB]) end.
   pose proof (ArithmeticWorkerBodySortApply.fields _ _ ArithmeticBinaryConstructors.AppNode _ _ (under _ _ _ PM) src) as children.
   eapply (ArithmeticWorkerBodySortApply.apply _ (up_parameters 8 P) (up 8 H) (up 8 b) (Var 1) (Var 5) (Var 6));[relax PM|relax PW|relax PN| | |].
   - eapply recurse;[relax PI|eapply right_equality;[exact ET|apply ArithmeticBinaryConstructors.first_bound]|eapply and_left;exact children| |exact ER|exact first_child].
     eapply listed_equal;[apply symmetry;exact EE|relax PL].
   - eapply recurse;[relax PI|eapply right_equality;[exact ET|apply ArithmeticBinaryConstructors.second_bound]|eapply and_right;exact children| |exact ER|exact second_child].
     eapply listed_equal;[apply symmetry;exact EE|relax PL].
   - eapply ArithmeticFactTransport.transport;[|exact application]. split;[exact ER|repeat (split;[apply eq_reflexivity|]);exact tt].
 }
 exact tt.
Defined.
Definition at_step G P H b t (M:derives G (conditions P)) (MB:derives G (ArithmeticInductionSyntax.before (ranks P H) b))
 (MW:derives G (worker P H))
 (I:derives G (ArithmeticInductionSyntax.before (property P H b) t)) : derives G (at_code P H b t).
Proof.
 pose proof (push 3 (worker_bound P) G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 3 (worker_bound P) G _ MB) as PN;unfold raise in PN;rewrite ArithmeticInductionSyntax.before_rename,ranks_rename in PN.
 pose proof (push 3 (worker_bound P) G _ MW) as PW;unfold raise in PW;rewrite worker_rename in PW.
 pose proof (push 3 (worker_bound P) G _ I) as PI;unfold raise in PI;rewrite ArithmeticInductionSyntax.before_rename,property_rename in PI.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro;eapply point_step;
 [relax PM|relax PN|relax PW|relax PI|apply under,under,here|apply under,here|apply here].
Defined.
Definition level_step G P H b (M:derives G (conditions P)) (MW:derives G (worker P H))
 (IR:derives G (ArithmeticInductionSyntax.before (ranks P H) b)) : derives G (level P H b).
Proof.
 assert (all:derives G (All (property P H b))).
 { apply ArithmeticStrongInduction.course_of_values;[apply at_bounded|].
   pose proof (renaming _ _ S M) as PM;rewrite conditions_rename in PM.
   pose proof (renaming _ _ S IR) as PN;rewrite ArithmeticInductionSyntax.before_rename,ranks_rename in PN.
   pose proof (renaming _ _ S MW) as PW;rewrite worker_rename in PW.
   apply all_intro,imp_intro;eapply at_step;[relax PM|relax PN|relax PW|rewrite <-past_property;apply here]. }
 unfold level;apply all_intro,imp_intro. pose proof (renaming _ _ S all) as X;cbn [rename_formula] in X;rewrite property_rename in X.
 pose proof (all_elim _ _ (Var 0) X) as Y;rewrite property_inst in Y;apply under;exact Y.
Defined.
Definition all_levels G P H (M:derives G (conditions P)) (MW:derives G (worker P H)) : derives G (All (ranks P H)).
Proof. apply ArithmeticStrongInduction.course_of_values;[apply bounded_all,at_bounded|].
 pose proof (renaming _ _ S M) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S MW) as PW;rewrite worker_rename in PW.
 apply all_intro,imp_intro;eapply level_step;[relax PM|relax PW|rewrite <-past_ranks;apply here]. Defined.
Definition replace G P H r n E t u (M:derives G (conditions P)) (MW:derives G (worker P H))
 (F:derives G (worker_fact P H r n E t u)) (B:derives G (entry P t)) (L:derives G (listed P E)) : derives G (entry P u).
Proof. pose proof (all_elim _ _ r (all_levels _ _ _ M MW)) as X;rewrite ranks_inst in X;exact (use_level _ _ _ _ _ _ _ _ X F B L). Defined.
Definition single G P H r n t u v (M:derives G (conditions P)) (MW:derives G (worker P H))
 (F:derives G (ArithmeticHereditaryFacts.fact H (Succ (worker_bound P)) SubstituteForm [r;Zero;n;t;u;v]))
 (T:derives G (entry P t)) (U:derives G (entry P u)) : derives G (entry P v).
Proof. pose proof (all_elim _ _ r (all_levels _ _ _ M MW)) as X;rewrite ranks_inst in X;exact (ArithmeticWorkerBodySortApply.substituted _ _ _ _ _ _ _ _ M MW X T U F). Defined.
End ArithmeticWorkerBodySortPreservation.
Print Assumptions ArithmeticWorkerBodySortPreservation.replace.
Print Assumptions ArithmeticWorkerBodySortPreservation.single.
