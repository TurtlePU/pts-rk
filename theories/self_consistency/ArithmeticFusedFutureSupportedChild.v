(** Return both original worker results and a reusable typing from the
    structurally earlier supported child. The induction hypothesis is
    restricted to this source frame and its genuine typed prefix worlds. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNaturalitySetup ArithmeticWorkerConstructionSetup ArithmeticTypedEnvironmentSyntax ArithmeticJointEnvironment
 ArithmeticOffsetEnvironmentBridge ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentTotality ArithmeticOffsetSubstitutionSetup ArithmeticTypingOffsetParameters ArithmeticTypedReplacementSyntax
 ArithmeticFusedWorkerRow ArithmeticFusedFutureTyping ArithmeticFusedFutureSibling ArithmeticFusedFutureRankOne ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureNestedSibling ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureSupportedPrior.
From PTSrk.SelfConsistency Require Import ArithmeticFusedEnvironmentWidth ArithmeticAdditionOrder ArithmeticOffsetEnvironmentCoherenceSyntax.
Module ArithmeticFusedFutureSupportedChild.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation K P:=(ArithmeticWorkerConstructionSetup.source (construction P)).
Local Abbreviation h P:=(ArithmeticTypingOffsetParameters.amount (prefixes P)).
Local Abbreviation cap P:=(ArithmeticFusedEnvironmentWidth.limit (ceiling P)).
Local Abbreviation nr:=ArithmeticHereditaryNaturalitySetup.rename_parameters.
Local Abbreviation nu:=ArithmeticHereditaryNaturalitySetup.up_parameters.
Local Abbreviation resources:=ArithmeticFusedFutureComputedEntry.resources.
Local Abbreviation prior:=ArithmeticFusedFutureSupportedPrior.prior.
Local Abbreviation data:=ArithmeticFusedWorkerRow.data.
Local Abbreviation point:=ArithmeticFusedFutureNestedSibling.point.
Local Abbreviation worlds:=ArithmeticFusedFutureNestedSibling.result.
Local Abbreviation outcome:=ArithmeticFusedFutureComputedEntry.result.
Local Abbreviation allocation:=ArithmeticFusedFutureComputedEntry.allocation.
Local Abbreviation world P d X:=(ArithmeticFusedFutureSibling.world (prefixes P) (depth P) (context P) d X).
Local Abbreviation obs P d F:=(ArithmeticOffsetEnvironmentBridge.output (maps P) d (depth P) (arity P) (env P) F).
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in getH R].
Definition start P N I B t A parent:=And (resources P N B t A) (And (entries P) (And (ArithmeticHereditaryNormalSyntax.normal (source P) (arity P) t)
 (And (data I t A (cap P)) (And (Le (Succ t) parent) (prior P I B parent))))).
Lemma start_ren P N I B t A parent f:rename_formula f (start P N I B t A parent)=start (ren f P) (nr f N) (rename_term f I) (rename_term f B) (rename_term f t) (rename_term f A) (rename_term f parent).
Proof. unfold start,data;cbn [rename_formula];rewrite ArithmeticFusedFutureComputedEntry.resources_ren,entries_ren,ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticFusedFutureSupportedPrior.prior_ren,ArithmeticFusedEnvironmentWidth.limit_ren;reflexivity. Qed.
Definition mapped G P N I B t A parent d X F (H:derives G (start P N I B t A parent)) (W:derives G (world P d X)) (E:derives G (obs P d F)):derives G (point P N B t A d X).
Proof. pose proof (and_left _ _ _ H) as R.
 pose proof (ArithmeticFusedFutureWorldEnvironment.at_world _ P d X F ltac:(getH R) W E ltac:(getH H)) as J.
 pose proof (and_left _ _ _ R) as M;pose proof (and_left _ _ _ M) as C0.
 assert (RD:derives G (ArithmeticFusedEnvironmentWidth.ready (source P) (target P) (ceiling P) (arity P) (domain P) (Add (depth P) d) F)).
 { unfold ArithmeticFusedEnvironmentWidth.ready. do 5 (apply and_intro;[first [getH C0|getH M|let V:=constr:(and_left _ _ _ (and_right _ _ _ C0)) in getH V]|]).
   apply and_intro;[eapply ArithmeticOrderDeductions.transitive with (t:=Add (depth P) (ArithmeticTypingOffsetParameters.amount (prefixes P)));[apply ArithmeticAdditionOrder.right_monotone;getH W|getH C0]|].
   eapply ArithmeticOrderDeductions.transitive with (t:=ArithmeticOffsetEnvironmentSetup.map_bound (maps P));[exact (ArithmeticOffsetEnvironmentCoherenceSyntax.map_field _ _ d (env P) F 2 ltac:(getH E))|getH C0]. }
 pose proof (ArithmeticFusedEnvironmentWidth.repack _ _ _ _ _ _ _ _ _ _ _ RD J) as Small.
 eapply (ArithmeticFusedFutureRankOne.actual _ N (maps P) (prefixes P) (source P) (K P) (target P) (ceiling P) B I (cap P) (arity P) (domain P) (depth P) (context P) (env P) t A d X F);
 [getH R|getH R|getH H|exact W|getH E|exact Small|getH H|].
 eapply (ArithmeticFusedFutureSupportedPrior.at_world _ P I B parent t A d X F);[getH R|getH H|getH H|getH H|getH R|exact W|exact E].
Defined.
Definition at_world G P N I B t A parent d X (H:derives G (start P N I B t A parent)) (W:derives G (world P d X)):derives G (point P N B t A d X).
Proof. pose proof (and_left _ _ _ H) as RS;pose proof (and_left _ _ _ RS) as M;pose proof (and_left _ _ _ M) as R;pose proof (and_left _ _ _ R) as C.
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite start_ren in PH. pose proof (renaming _ _ Datatypes.S W) as PW;rewrite ArithmeticFusedFutureSibling.world_ren in PW.
 eapply ex_elim;[exact (ArithmeticOffsetEnvironmentTotality.map_total G (maps P) d (depth P) (arity P) (env P) ltac:(getH C)
 (transitive G d (h P) (ArithmeticOffsetEnvironmentSetup.base_bound (maps P)) ltac:(getH W) ltac:(getH R)) ltac:(getH M))|].
 unfold shift_formula;rewrite ArithmeticFusedFutureNestedSibling.point_ren;eapply (mapped _ (ren Datatypes.S P) (nr Datatypes.S N) (shift_term I) (shift_term B) (shift_term t) (shift_term A) (shift_term parent) (shift_term d) (shift_term X) (Var 0));[apply under;exact PH|apply under;exact PW|eapply and_right;apply here]. Defined.
Definition all_worlds G P N I B t A parent (H:derives G (start P N I B t A parent)):derives G (worlds P N B t A).
Proof. pose (b:=ArithmeticFusedFutureTyping.box (prefixes P));pose proof (push 2 b G _ H) as PH;unfold raise in PH;rewrite start_ren in PH.
 apply introduce,imp_intro;eapply (at_world _ (lift 2 P) (nu 2 N) (up 2 I) (up 2 B) (up 2 t) (up 2 A) (up 2 parent) (Var 1) (Var 0));[apply under;exact PH|apply here]. Defined.
Definition root G P N I B t A L parent (H:derives G (start P N I B t A parent)) (D:derives G (data I t A L))
 (R:derives G (ArithmeticFusedWorkerRow.room (target P) B one (depth P) (context P) (env P) t A))
 (WF:derives G (ArithmeticFusedWorkerRow.wf (target P) (depth P) (context P)))
 (E:derives G (ArithmeticJointEnvironment.environment (source P) (target P) (target P) L one (arity P) (domain P) (depth P) (context P) (env P))):
 derives G (ArithmeticTypedReplacementSyntax.result (source P) (target P) B (worker_bound (target P)) (worker_table (target P)) one (arity P) (domain P) (depth P) (context P) (env P) t A).
Proof. pose proof (and_left _ _ _ H) as Q.
 pose proof (ArithmeticFusedFutureSupportedPrior.at_base _ P I B parent t A L ltac:(getH Q) ltac:(getH H) ltac:(getH H) ltac:(getH H) ltac:(getH Q) (and_left _ _ _ D)) as T.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ T D) R) ltac:(getH Q)) ltac:(getH H)) WF) E). Defined.
Definition construct G P N I B t A L parent (H:derives G (start P N I B t A parent)) (M:derives G (allocation P N)) (D:derives G (data I t A L))
 (R:derives G (ArithmeticFusedWorkerRow.room (target P) B one (depth P) (context P) (env P) t A))
 (WF:derives G (ArithmeticFusedWorkerRow.wf (target P) (depth P) (context P)))
 (E:derives G (ArithmeticJointEnvironment.environment (source P) (target P) (target P) L one (arity P) (domain P) (depth P) (context P) (env P))):
 derives G (outcome P B t A).
Proof. pose proof (root _ P N I B t A L parent H D R WF E) as OLD. pose proof (all_worlds _ P N I B t A parent H) as F.
 pose proof (push 2 B G _ H) as PH;unfold raise in PH;rewrite start_ren in PH.
 pose proof (push 2 B G _ M) as PM;unfold raise in PM;rewrite ArithmeticFusedFutureComputedEntry.allocation_ren in PM.
 pose proof (push 2 B G _ (and_left _ _ _ E)) as PE;unfold raise in PE;rewrite scoped_rename in PE.
 pose proof (push 2 B G _ F) as PF;unfold raise,worlds in PF;rewrite ArithmeticFusedFutureSibling.worlds_ren in PF.
 eapply (ArithmeticBoundedBlockMapping.map_block 2 B);[|exact OLD].
 eapply (ArithmeticFusedFutureComputedEntry.from_worlds _ (lift 2 P) (nu 2 N) (up 2 B) (up 2 t) (up 2 A) (Var 1) (Var 0));[apply under;getH PH|apply under;exact PM|apply under;exact PE|apply here|apply under;exact PF].
Defined.
End ArithmeticFusedFutureSupportedChild.
Print Assumptions ArithmeticFusedFutureSupportedChild.construct.
