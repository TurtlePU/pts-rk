(** Every locally priced sweep is also a literal edge of one fixed global pass table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticDomainSyntax ArithmeticDomainDeductions ArithmeticCallBounds ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticParallelPassBounds ArithmeticParallelPassData ArithmeticParallelPassModels ArithmeticParallelPassExistence ArithmeticParallelPassInduction
 ArithmeticParallelPassCarrier ArithmeticParallelPassBudget ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticNormalizedProgram ArithmeticWorkerBodyRankOneResult
 ArithmeticWorkerBodyParallelProgram ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticSourceModelWitnesses.
Module ArithmeticParallelPassShared.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticParallelPassBounds.ArithmeticParallelPassBounds
 ArithmeticParallelPassData.ArithmeticParallelPassData.
Local Notation code:=ArithmeticWorkerBodyRankOneResult.code.
Local Ltac select_model H k:=do k eapply and_right;eapply and_left;exact H.
Definition edge G w W p P n t u (M:derives G (ready w p)) (K:derives G (ready W P)) (B:derives G (Le w W)) (F:derives G (run w p n t u)):
 derives G (run W P n t u).
Proof.
 pose proof (ArithmeticParallelPassBudget.size_monotone G 1 w W B) as R.
 pose proof (ArithmeticParallelPassBudget.size_monotone G 2 w W B) as S.
 pose proof (ArithmeticParallelPassBudget.size_monotone G 3 w W B) as N.
 pose proof (ArithmeticParallelPassBudget.size_monotone G 4 w W B) as V.
 unfold run;eapply ArithmeticParallelPassCarrier.lift;[exact V|apply ArithmeticSuccessorDeductions.successor_monotone;exact R|
 eapply ArithmeticModelCarrier.original_included;[exact R|eapply and_left;eapply and_right;exact M|eapply and_left;eapply and_right;exact K]|
 apply ArithmeticSuccessorDeductions.successor_monotone;exact N| |eapply and_left;do 4 eapply and_right;exact M|eapply and_left;do 4 eapply and_right;exact K|exact F].
 eapply (ArithmeticRelativeModelCarrier.included_models _ ArithmeticNormalizedProgram.program);[exact N|apply ArithmeticSuccessorDeductions.successor_monotone;exact S|
 eapply ArithmeticModelCarrier.original_included;[exact S|eapply and_left;do 2 eapply and_right;exact M|eapply and_left;do 2 eapply and_right;exact K]|
 eapply and_left;do 3 eapply and_right;exact M|eapply and_left;do 3 eapply and_right;exact K].
Defined.
Definition item W P w n t u:=And (run W P n t u) (And (scope W P n u) (Le (Add n u) (ArithmeticTermTowerBounds.iterate 26 w))).
Lemma item_rename W P w n t u f:rename_formula f (item W P w n t u)=item (rename_term f W) (acted f P) (rename_term f w) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. unfold item;cbn [rename_formula rename_term];rewrite run_rename,scope_rename,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Definition global G w W p P n t u (M:derives G (ready w p)) (K:derives G (ready W P)) (B:derives G (Le w W)) (N:derives G (Le n w))
 (V:derives G (all_data w p n t u)):derives G (item W P w n t u).
Proof. unfold item;apply and_intro;[eapply edge;[exact M|exact K|exact B|eapply and_left;eapply and_right;exact V]|apply and_intro].
 - unfold scope;eapply ArithmeticModelCarrier.original_fact;[exact (ArithmeticParallelPassBudget.size_monotone G 2 w W B)|
 eapply and_left;do 2 eapply and_right;exact M|eapply and_left;do 2 eapply and_right;exact K|eapply and_left;do 2 eapply and_right;exact V].
 - eapply ArithmeticParallelPassBudget.sweep_price;[exact N|eapply and_left;exact V].
Defined.
Definition shared W P w n t:=BEx (code w) (item (shift_term W) (acted Datatypes.S P) (shift_term w) (shift_term n) (shift_term t) (Var 0)).
Lemma item_subst W P w n t u f:subst_formula f (item W P w n t u)=item (subst_term f W) (fun i=>subst_term f (P i)) (subst_term f w) (subst_term f n) (subst_term f t) (subst_term f u).
Proof. unfold item;cbn [subst_formula subst_term];rewrite run_subst,scope_subst,ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma shared_rename W P w n t f:rename_formula f (shared W P w n t)=shared (rename_term f W) (acted f P) (rename_term f w) (rename_term f n) (rename_term f t).
Proof. unfold shared,BEx;cbn [rename_formula rename_term];rewrite item_rename,!rename_shift,ArithmeticWorkerBodyRankOneResult.code_rename;
 unfold item,run,scope,acted;rewrite !rename_shift;reflexivity. Qed.
Definition pack G W P w n t u (B:derives G (Le u (code w))) (H:derives G (item W P w n t u)):derives G (shared W P w n t).
Proof.
 unfold shared,BEx;eapply ex_intro with (t:=u);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite item_subst,!instantiate_shift_term.
 apply and_intro;[exact B|];unfold item,run,scope,acted;rewrite !instantiate_shift_term;exact H.
Defined.
Theorem sweep G W P w n t (M:derives G (ready W P)) (B:derives G (Le w W)) (N:derives G (Le (Add n t) w)) (S:derives G (scope W P n t)):
 derives G (shared W P w n t).
Proof.
 apply (ArithmeticParallelPassModels.all_tables G w);intros K f p mv bounds K1;rewrite shared_rename.
 pose proof (mv _ M) as M1;rewrite ready_rename in M1;pose proof (mv _ B) as B1;pose proof (mv _ N) as N1;cbn [rename_formula rename_term] in N1.
 pose proof (mv _ S) as S1;rewrite scope_rename in S1.
 assert (F:derives K (ArithmeticParallelPassData.next (rename_term f w) p (rename_term f n) (rename_term f t))).
 {eapply ArithmeticParallelPassInduction.total;[exact K1|exact N1|eapply ArithmeticParallelPassExistence.scoped;[eapply and_left;do 2 eapply and_right;exact M1|exact K1|exact N1|exact S1]]. }
 eapply (open_result _ _ _ _ _ _ F);intros J g u m HU.
 pose proof (m _ M1) as M2;rewrite ready_rename in M2;pose proof (m _ K1) as K2;rewrite ready_rename in K2.
 pose proof (m _ B1) as B2;pose proof (m _ N1) as N2;cbn [rename_formula rename_term] in N2.
 rewrite shared_rename;eapply pack;[eapply and_left;exact HU|].
 eapply global;[exact K2|exact M2|exact B2|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact N2]|exact HU].
Qed.
End ArithmeticParallelPassShared.
Print Assumptions ArithmeticParallelPassShared.edge.
Print Assumptions ArithmeticParallelPassShared.sweep.
