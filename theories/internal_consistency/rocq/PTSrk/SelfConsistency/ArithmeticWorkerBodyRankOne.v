(** One complete rank-one replacement. At every application, including one
    whose function was itself computed by beta, the two child budgets are
    charged to the disjoint codes in the original source node. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticPrefixRules ArithmeticStrongInduction ArithmeticInductionSyntax
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticHereditaryProgram
 ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticRelativeHornArguments ArithmeticRelativeHornCases ArithmeticRelativeHornSyntax
 ArithmeticFactTransport ArithmeticCallBounds ArithmeticRawReplacementProgram ArithmeticEnvironmentNodesSetup ArithmeticEnvironmentNodesPreservation
 ArithmeticBoundedTermNodes ArithmeticSharedEnvironmentAgreement ArithmeticWorkerBodyZeroProjection ArithmeticWorkerBodyIdentityCounts
 ArithmeticWorkerBodyRankOneSyntax ArithmeticWorkerBodyRankOneWeight ArithmeticWorkerBodyRankOneCounts ArithmeticWorkerBodyRankOneApply.
Module ArithmeticWorkerBodyRankOne.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticEnvironmentNodesSetup.ArithmeticEnvironmentNodesSetup ArithmeticWorkerBodyRankOneCounts.ArithmeticWorkerBodyRankOneCounts
 ArithmeticWorkerBodyRankOneSyntax.ArithmeticWorkerBodyRankOneSyntax.

Definition weight_equal G b t s (E:derives G (Eq t s)) : derives G (Eq (weight b t) (weight b s)).
Proof. apply exponential,multiplication_right;exact E. Defined.
Definition one_rank G P H r n E t u (R:derives G (Eq r (Succ Zero)))
 (F:derives G (ArithmeticHereditaryFacts.fact H (Succ (raw_bound P)) Replace [r;n;E;t;u])) : derives G (one P H n E t u).
Proof. eapply ArithmeticFactTransport.transport;[|exact F];split;[exact R|repeat (split;[apply eq_reflexivity|]);exact tt]. Defined.
Definition recurse G P H b t a n E u r (I:derives G (ArithmeticInductionSyntax.before (property P H b) t))
 (B:derives G (Le (weight b t) (entry_bound P))) (aT:derives G (Le (Succ a) t)) (L:derives G (listed (at_budget P b) E))
 (R:derives G (Eq r (Succ Zero))) (F:derives G (ArithmeticHereditaryFacts.fact H (Succ (raw_bound P)) Replace [r;n;E;a;u])) :
 derives G (count P (weight b a) u).
Proof. eapply use;[exact (child _ _ _ _ _ _ I aT)|exact (one_rank _ _ _ _ _ _ _ _ R F)|
 eapply transitive;[apply ArithmeticWorkerBodyRankOneWeight.monotone,ArithmeticCallBounds.forget_successor;exact aT|exact B]|exact L]. Defined.

Ltac at_clause h w ctx M MB MW I B L V :=
 pose proof (push h w ctx _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM;
 pose proof (push h w ctx _ MB) as PN;unfold raise in PN;rewrite conditions_rename in PN;
 pose proof (push h w ctx _ MW) as PW;unfold raise in PW;rewrite ArithmeticWorkerBodyIdentityCounts.worker_rename in PW;
 pose proof (push h w ctx _ I) as PI;unfold raise in PI;rewrite ArithmeticInductionSyntax.before_rename,property_rename in PI;
 pose proof (push h w ctx _ B) as PB;unfold raise in PB;cbn [rename_formula] in PB;
 pose proof (push h w ctx _ L) as PL;unfold raise in PL;rewrite listed_rename in PL;
 pose proof (push h w ctx _ V) as PV;unfold raise in PV;cbn [rename_formula] in PV;
 unfold branch,raise;rewrite count_rename.
Ltac args_at r args input ER EE ET EU :=
 ArithmeticWorkerBodyZeroProjection.argument_at r Replace args input 0 ER;
 ArithmeticWorkerBodyZeroProjection.argument_at r Replace args input 2 EE;
 ArithmeticWorkerBodyZeroProjection.argument_at r Replace args input 3 ET;
 ArithmeticWorkerBodyZeroProjection.argument_at r Replace args input 4 EU.
Ltac to_local ET EU :=
 eapply ArithmeticBoundedTermNodes.transport;[exact EU|];
 eapply ArithmeticBoundedTermNodes.enlarge;[eapply right_equality;[eapply weight_equal;exact ET|apply reflexive]|].
Definition point_step G P H b n E t u (M:derives G (conditions P)) (MB:derives G (conditions (at_budget P b)))
 (MW:derives G (ArithmeticWorkerBodyIdentityCounts.worker P H))
 (I:derives G (ArithmeticInductionSyntax.before (property P H b) t)) (F:derives G (one P H n E t u))
 (B:derives G (Le (weight b t) (entry_bound P))) (L:derives G (listed (at_budget P b) E)) : derives G (count P (weight b t) u).
Proof.
 pose proof (ArithmeticHereditaryConstructors.recursive_field G _ H Replace [Succ Zero;n;E;t;u] 4 F) as V;cbn [nth] in V.
 eapply (ArithmeticHereditaryFacts.cases _ Replace (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) H (Succ (raw_bound P))
 [Succ Zero;n;E;t;u]);[|exact MW|exact F].
 split;[|].
 { at_clause 4 (raw_bound P) G M MB MW I B L V.
   args_at replace_sort [Var 0;Var 1;Var 2;unary TSort (Var 3);unary TSort (Var 3)] [Succ Zero;n;E;t;u] ER EE ET EU.
   to_local ET EU.
   eapply (ArithmeticBoundedTermNodes.leaf _ _ _ _ false);[eapply node_model;relax PM|apply ArithmeticWorkerBodyRankOneWeight.positive|].
   eapply (head _ (up_parameters 4 P));[relax PM|eapply left_equality;[apply symmetry;exact EU|relax PV]|].
   eapply transitive;[apply ArithmeticWorkerBodyRankOneWeight.positive|relax PB]. }
 split;[|].
 { at_clause 6 (raw_bound P) G M MB MW I B L V.
   args_at replace_variable [Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5] [Succ Zero;n;E;t;u] ER EE ET EU.
   to_local ET EU.
   ArithmeticWorkerBodyZeroProjection.recursive_at replace_variable 0 EnvGet [Var 2;Var 4;Var 5] get.
   eapply ArithmeticBoundedTermNodes.enlarge;[apply ArithmeticWorkerBodyRankOneWeight.leaf|].
   eapply (ArithmeticEnvironmentNodesPreservation.get _ (at_budget (up_parameters 6 P) (up 6 b)) (Var 2) (Var 4) (Var 5));
   [relax PN|eapply listed_equal;[apply symmetry;exact EE|relax PL]|].
   eapply (ArithmeticSharedEnvironmentAgreement.get_preserved _ true false);[relax PW|exact (raw_model _ _ (under _ _ _ PM))|exact get]. }
 split;[|].
 { at_clause 8 (raw_bound P) G M MB MW I B L V.
   args_at (replace_binder TPi) [Var 0;Var 1;Var 2;binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)] [Succ Zero;n;E;t;u] ER EE ET EU.
   to_local ET EU.
   ArithmeticWorkerBodyZeroProjection.recursive_at (replace_binder TPi) 0 Replace [Var 0;Var 1;Var 2;Var 3;Var 5] first_child.
   ArithmeticWorkerBodyZeroProjection.recursive_at (replace_binder TPi) 1 EnvShift [Var 2;Var 7] shift.
   ArithmeticWorkerBodyZeroProjection.recursive_at (replace_binder TPi) 2 Replace [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6] second_child.
   eapply (node _ (up_parameters 8 P) ArithmeticBinaryConstructors.PiNode _ _ (weight (up 8 b) (Var 3)) (weight (up 8 b) (Var 4)));
   [relax PM|eapply left_equality;[apply symmetry;exact EU|relax PV]|eapply left_equality;[apply symmetry,weight_equal;exact ET|relax PB]|
   apply ArithmeticWorkerBodyRankOneWeight.node| |].
   - eapply recurse;[relax PI|relax PB|eapply right_equality;[exact ET|apply ArithmeticBinaryConstructors.first_bound]| |exact ER|exact first_child].
     eapply listed_equal;[apply symmetry;exact EE|relax PL].
   - eapply recurse;[relax PI|relax PB|eapply right_equality;[exact ET|apply ArithmeticBinaryConstructors.second_bound]| |exact ER|exact second_child].
     eapply (ArithmeticEnvironmentNodesPreservation.lift _ (at_budget (up_parameters 8 P) (up 8 b)) (Var 2) (Var 7));
     [relax PN|eapply listed_equal;[apply symmetry;exact EE|relax PL]| |].
     + eapply (ArithmeticSharedEnvironmentAgreement.map_preserved _ true false);[relax PW|exact (raw_model _ _ (under _ _ _ PM))|exact shift].
     + exact (ArithmeticHereditaryConstructors.recursive_field _ _ _ Replace
       [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6] 2 second_child).
 }
 split;[|].
 { at_clause 8 (raw_bound P) G M MB MW I B L V.
   args_at (replace_binder TLam) [Var 0;Var 1;Var 2;binary TLam (Var 3) (Var 4);binary TLam (Var 5) (Var 6)] [Succ Zero;n;E;t;u] ER EE ET EU.
   to_local ET EU.
   ArithmeticWorkerBodyZeroProjection.recursive_at (replace_binder TLam) 0 Replace [Var 0;Var 1;Var 2;Var 3;Var 5] first_child.
   ArithmeticWorkerBodyZeroProjection.recursive_at (replace_binder TLam) 1 EnvShift [Var 2;Var 7] shift.
   ArithmeticWorkerBodyZeroProjection.recursive_at (replace_binder TLam) 2 Replace [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6] second_child.
   eapply (node _ (up_parameters 8 P) ArithmeticBinaryConstructors.LamNode _ _ (weight (up 8 b) (Var 3)) (weight (up 8 b) (Var 4)));
   [relax PM|eapply left_equality;[apply symmetry;exact EU|relax PV]|eapply left_equality;[apply symmetry,weight_equal;exact ET|relax PB]|
   apply ArithmeticWorkerBodyRankOneWeight.node| |].
   - eapply recurse;[relax PI|relax PB|eapply right_equality;[exact ET|apply ArithmeticBinaryConstructors.first_bound]| |exact ER|exact first_child].
     eapply listed_equal;[apply symmetry;exact EE|relax PL].
   - eapply recurse;[relax PI|relax PB|eapply right_equality;[exact ET|apply ArithmeticBinaryConstructors.second_bound]| |exact ER|exact second_child].
     eapply (ArithmeticEnvironmentNodesPreservation.lift _ (at_budget (up_parameters 8 P) (up 8 b)) (Var 2) (Var 7));
     [relax PN|eapply listed_equal;[apply symmetry;exact EE|relax PL]| |].
     + eapply (ArithmeticSharedEnvironmentAgreement.map_preserved _ true false);[relax PW|exact (raw_model _ _ (under _ _ _ PM))|exact shift].
     + exact (ArithmeticHereditaryConstructors.recursive_field _ _ _ Replace
       [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6] 2 second_child).
 }
 split;[|].
 { at_clause 8 (raw_bound P) G M MB MW I B L V.
   args_at replace_application [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [Succ Zero;n;E;t;u] ER EE ET EU.
   to_local ET EU.
   ArithmeticWorkerBodyZeroProjection.recursive_at replace_application 0 Replace [Var 0;Var 1;Var 2;Var 3;Var 5] first_child.
   ArithmeticWorkerBodyZeroProjection.recursive_at replace_application 1 Replace [Var 0;Var 1;Var 2;Var 4;Var 6] second_child.
   ArithmeticWorkerBodyZeroProjection.recursive_at replace_application 2 Apply [Var 0;Var 1;Var 5;Var 6;Var 7] application.
   eapply (ArithmeticWorkerBodyRankOneApply.apply_one _ (up_parameters 8 P) (up 8 H) (Var 1) (up 8 b) (Var 3) (Var 4) (Var 5) (Var 6));[relax PM|relax PW| | | |].
   - eapply left_equality;[apply symmetry,weight_equal;exact ET|relax PB].
   - eapply recurse;[relax PI|relax PB|eapply right_equality;[exact ET|apply ArithmeticBinaryConstructors.first_bound]| |exact ER|exact first_child].
     eapply listed_equal;[apply symmetry;exact EE|relax PL].
   - eapply recurse;[relax PI|relax PB|eapply right_equality;[exact ET|apply ArithmeticBinaryConstructors.second_bound]| |exact ER|exact second_child].
     eapply listed_equal;[apply symmetry;exact EE|relax PL].
   - eapply ArithmeticFactTransport.transport;[|exact application]. split;[exact ER|repeat (split;[apply eq_reflexivity|]);exact tt].
 }
 exact tt.
Defined.
Definition at_step G P H b t (M:derives G (conditions P)) (MB:derives G (conditions (at_budget P b)))
 (MW:derives G (ArithmeticWorkerBodyIdentityCounts.worker P H))
 (I:derives G (ArithmeticInductionSyntax.before (property P H b) t)) : derives G (at_code P H b t).
Proof.
 pose proof (push 3 (raw_bound P) G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 3 (raw_bound P) G _ MB) as PN;unfold raise in PN;rewrite conditions_rename in PN.
 pose proof (push 3 (raw_bound P) G _ MW) as PW;unfold raise in PW;rewrite ArithmeticWorkerBodyIdentityCounts.worker_rename in PW.
 pose proof (push 3 (raw_bound P) G _ I) as PI;unfold raise in PI;rewrite ArithmeticInductionSyntax.before_rename,property_rename in PI.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro;eapply point_step;
 [relax PM|relax PN|relax PW|relax PI|apply under,under,here|apply under,here|apply here].
Defined.
Definition bound G P H b n E t u (M:derives G (conditions P)) (MW:derives G (ArithmeticWorkerBodyIdentityCounts.worker P H))
 (positive:derives G (Le (Succ Zero) b)) (small:derives G (Le b (entry_bound P)))
 (L:derives G (listed (at_budget P b) E)) (B:derives G (Le (weight b t) (entry_bound P)))
 (F:derives G (one P H n E t u)) : derives G (count P (weight b t) u).
Proof.
 pose proof (narrow _ _ _ M positive small) as MB.
 assert (all:derives G (All (property P H b))).
 { apply ArithmeticStrongInduction.course_of_values;[apply at_bounded|].
   pose proof (renaming _ _ S M) as PM;rewrite conditions_rename in PM.
   pose proof (renaming _ _ S MB) as PN;rewrite conditions_rename in PN.
   pose proof (renaming _ _ S MW) as PW;rewrite ArithmeticWorkerBodyIdentityCounts.worker_rename in PW.
   apply all_intro,imp_intro;eapply at_step;[relax PM|relax PN|relax PW|].
   rewrite <-past_property;apply here. }
 pose proof (all_elim _ _ t all) as X;rewrite property_inst in X;exact (use _ _ _ _ _ _ _ _ X F B L).
Defined.
End ArithmeticWorkerBodyRankOne.
Print Assumptions ArithmeticWorkerBodyRankOne.bound.
