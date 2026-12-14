(** Every length of genuine greedy history from any independently observed
    normal form ends at that same form. The pass tables need not be ordered. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticFactTransport ArithmeticBoundedDigits ArithmeticNormalHistorySyntax ArithmeticParallelPassObservation ArithmeticParallelPassFunctionality ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant ArithmeticParallelHistorySortAgreement ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticWorkerBodyParallelProgram ArithmeticTypedSourceParallelContractum ArithmeticLambdaWorkerProfile.
Module ArithmeticParallelNormalEndpoint.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticParallelHistoryInvariantSyntax.ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant.ArithmeticParallelHistoryInvariant.
Local Abbreviation shifted:=ArithmeticParallelPassObservation.ren.
Local Abbreviation chain q n x y l L:=(ArithmeticNormalHistorySyntax.history (q 0) (q 5) n x y l L).
Definition sealed G p q n x u v (P:derives G (frame p)) (Q:derives G (frame q)) (F:derives G (fixed p n x)) (A:derives G (actual q n u v)) (E:derives G (Eq u x)):derives G (Eq v x).
Proof. apply symmetry;eapply ArithmeticParallelPassFunctionality.normal_fixed;[exact P|exact Q|exact F|]. eapply ArithmeticFactTransport.transport;[|exact A];split;[apply eq_reflexivity|split;[exact E|split;[apply eq_reflexivity|exact tt]]]. Defined.
Definition seal G p q n x y l L (P:derives G (frame p)) (Q:derives G (frame q)) (F:derives G (fixed p n x)):
 derives G (closure (Config (q 0) (q 5) n L l y (Pinned x))).
Proof. do 2 apply all_intro;do 2 apply imp_intro.
 eapply (sealed _ (shifted S (shifted S p)) (shifted S (shifted S q)) (shift_term (shift_term n)) (shift_term (shift_term x)) (Var 1) (Var 0));[ArithmeticParallelHistorySortAgreement.twice P frame_rename|ArithmeticParallelHistorySortAgreement.twice Q frame_rename|ArithmeticParallelHistorySortAgreement.twice F fixed_rename|apply under,here|apply here]. Defined.
Theorem history G p q n x y l L (P:derives G (frame p)) (Q:derives G (frame q)) (F:derives G (fixed p n x)) (H:derives G (chain q n x y l L)):derives G (Eq y x).
Proof. eapply (suffix G (Config (q 0) (q 5) n L l y (Pinned x)) l x);[exact (seal G p q n x y l L P Q F)|exact (ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ H)|exact (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ H)|apply reflexive|exact (ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ H)|apply eq_reflexivity]. Qed.
Theorem prefix G p q n x y l (P:derives G (frame p)) (Q:derives G (frame q)) (F:derives G (fixed p n x)) (H:derives G (ArithmeticLambdaWorkerProfile.prefix (q 0) (q 5) n x y l)):derives G (Eq y x).
Proof.
 pose proof (renaming _ _ S P) as pp;rewrite frame_rename in pp;pose proof (renaming _ _ S Q) as qq;rewrite frame_rename in qq;pose proof (renaming _ _ S F) as ff;rewrite fixed_rename in ff.
 eapply ex_elim;[exact H|];unfold shift_formula;cbn [rename_formula];eapply (history _ (shifted S p) (shifted S q) (shift_term n) (shift_term x) (shift_term y) (shift_term l) (Var 0));[apply under;exact pp|apply under;exact qq|apply under;exact ff|eapply and_right;apply here]. Qed.
Theorem from_normal G P q n x y l (M:derives G (ArithmeticHereditaryNormalSetup.conditions P)) (Q:derives G (frame q)) (F:derives G (ArithmeticHereditaryNormalSyntax.normal P n x)) (H:derives G (ArithmeticLambdaWorkerProfile.prefix (q 0) (q 5) n x y l)):derives G (Eq y x).
Proof.
 pose proof (renaming _ _ S M) as mm;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in mm;pose proof (renaming _ _ S Q) as qq;rewrite frame_rename in qq.
 pose proof (renaming _ _ S F) as ff;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in ff;pose proof (renaming _ _ S H) as hh;rewrite ArithmeticLambdaWorkerProfile.prefix_rename in hh.
 eapply ex_elim;[exact (ArithmeticWorkerBodyParallelProgram.exists_model G Zero (ArithmeticHereditaryNormalSetup.syntax_table P) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound P)) (ArithmeticHereditaryNormalSetup.normal_table P) (Succ (ArithmeticHereditaryNormalSetup.normal_bound P)))|].
 unfold shift_formula;cbn [rename_formula];eapply (prefix _ (ArithmeticTypedSourceParallelContractum.source (ArithmeticHereditaryNormalSetup.rename_parameters S P) (Var 0)) (shifted S q) (shift_term n) (shift_term x) (shift_term y) (shift_term l));[unfold frame;apply and_intro;[apply ArithmeticHereditaryNormalSetup.original_model;apply under;exact mm|apply and_intro;[apply ArithmeticHereditaryNormalSetup.normal_model;apply under;exact mm|eapply and_right;apply here]]|apply under;exact qq|apply or_left,under;exact ff|apply under;exact hh]. Qed.
End ArithmeticParallelNormalEndpoint.
Print Assumptions ArithmeticParallelNormalEndpoint.from_normal.
