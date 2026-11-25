(** Hidden domain formation at the physical captured frame. The operand
    premise supplies the source normality reason for its own classifier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornArguments
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax
 ArithmeticArgumentPruning ArithmeticFusedFutureFrameEntries ArithmeticWorkerConstructionSetup
 ArithmeticFusedCapturedActivation ArithmeticFusedCapturedCall ArithmeticFusedCapturedIndexCall ArithmeticFusedCapturedPrefix
 ArithmeticFusedClosureEnvironment ArithmeticFusedZeroSortedResult ArithmeticFusedCapturedNumerics
 ArithmeticTypingRowDescent ArithmeticPositiveMonotonicity.
Module ArithmeticFusedPrepaidHiddenDomain.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module H0:=ArithmeticFusedCapturedActivation.ArithmeticFusedCapturedActivation.
Module I:=ArithmeticFusedCapturedIndexCall.ArithmeticFusedCapturedIndexCall.
Module R:=ArithmeticTypingRowDescent.ArithmeticTypingRowDescent.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation Q:=ArithmeticFusedCapturedPrefix.target.
Local Abbreviation sort:=(unary TSort).
Local Abbreviation sorted:=ArithmeticFusedZeroSortedResult.sorted.
Local Abbreviation app:=ArithmeticNormalizedProgram.typing_application.
Local Abbreviation ty:=(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing).
Local Abbreviation aligned O P s v q k C E:=(ArithmeticFusedClosureEnvironment.state_index_at O P (Q s v)
 (K s) (bound s) q k C (depth v) (context v) E).
Definition projections G O Lt x
 (matrix:derives G (ArithmeticRelativeHornActions.matrix app (syntax_table O) (Succ (syntax_bound O)) Lt (R.carrier O) x)):
 derives G (And (ArithmeticCheckerFacts.fact (up 15 Lt) (up 15 (R.carrier O)) ty [Var 0;Var 1;Var 3;Var 4])
 (ArithmeticCheckerFacts.fact (up 15 Lt) (up 15 (R.carrier O)) ty [Var 0;Var 1;Var 4;sort (Var 9)])).
Proof.
 apply and_intro.
 - exact (ArithmeticRelativeHornArguments.recursive_premise G app (syntax_table O) (Succ (syntax_bound O)) Lt (R.carrier O) x
    1 ty [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl matrix).
 - exact (ArithmeticRelativeHornArguments.recursive_premise G app (syntax_table O) (Succ (syntax_bound O)) Lt (R.carrier O) x
    3 ty [Var 0;Var 1;Var 4;sort (Var 9)] ltac:(cbn;lia) eq_refl matrix).
Defined.
Definition prepare mode G O P s v q k C E t A a (h:H0.requirements G O s v)
 (credit:derives G (Le q (bound s))) (env:derives G (aligned O P s v q k C E))
 (arg:derives G (ArithmeticFusedCapturedCall.normal_reason mode O k C A t)) (formation:derives G (typing O k C A (sort a))):
 derives G (I.inputs mode t O P s v q k C E A (sort a)).
Proof.
 unfold I.inputs,I.core;do 12 (apply and_intro;[first [exact credit|exact env|exact arg|exact formation|
  exact (H0.width_bound h)|exact (H0.funded h)|exact (H0.started h)|exact (H0.source_bound h)|exact (H0.time_bound h)|
  exact (H0.span_bound h)|exact (H0.original h)|exact (H0.prefix h)]|]);exact (H0.wellformed h).
Defined.

Definition result J K0 width n D E A a:=exists_block 2 width
 (And (replaced (up_parameters 2 K0) Zero (up 2 n) (up 2 E) (up 2 A) (Var 1))
 (And (replaced (up_parameters 2 K0) Zero (up 2 n) (up 2 E) (sort (up 2 a)) (Var 0))
      (sorted (up_parameters 2 J) (up 2 n) (up 2 D) (Var 1) (up 2 a)))).
Definition collect G K0 J cap k C n D E A a (model:derives G (conditions K0))
 (out:derives G (ArithmeticTypedReplacementSyntax.result J J cap (worker_bound K0) (worker_table K0)
      Zero k C n D E A (sort a))):derives G (result J K0 cap n D E A a).
Proof.
 pose proof (push 2 cap G _ model) as mm;unfold raise in mm;rewrite conditions_rename in mm.
 unfold result;eapply (ArithmeticBoundedBlockMapping.map_block 2);[|exact out].
 match goal with |-derives ?H _=>assert (pt:derives H (ArithmeticTypedReplacementSyntax.point (up_parameters 2 J) (up_parameters 2 J)
   (up 2 (worker_bound K0)) (up 2 (worker_table K0)) Zero (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E)
   (up 2 A) (sort (up 2 a)) (Var 1) (Var 0))) end.
 { unfold ArithmeticClauseFormula.up;rewrite <-ArithmeticArgumentPruning.unary_rename;apply here. }
 apply and_intro;[exact (and_left _ _ _ pt)|apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ pt))|]].
 eapply (ArithmeticFusedZeroSortedResult.classifier_point _ (up_parameters 2 J) (up_parameters 2 K0)
   (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (up 2 A) (up 2 a) (Var 1) (Var 1) (Var 0));
   [apply under;exact mm|exact (and_left _ _ _ pt)|exact pt].
Defined.

Local Abbreviation physical O s v E A a:=(result (interpretation s) (K s) (ArithmeticFusedCapturedNumerics.width O s)
  (depth v) (context v) E A a).
Definition formed G O P s v q k C E t A a (h:H0.requirements G O s v)
 (credit:derives G (Le q (bound s))) (env:derives G (aligned O P s v q k C E))
 (arg:derives G (typing O k C t A)) (formation:derives G (typing O k C A (sort a))):
 derives G (physical O s v E A a).
Proof.
 eapply (collect G (K s) (interpretation s) _ k C);[exact (ArithmeticFusedCapturedNumerics.worker_conditions _ _ _ (H0.started h))|
   eapply I.total_for;exact (prepare true G O P s v q k C E t A a h credit env arg formation)].
Defined.

Definition row G O P s v q E x
 (h:H0.requirements G (up_parameters 15 O) s v)
 (credit:derives G (Le q (bound s))) (env:derives G (aligned (up_parameters 15 O) P s v q (Var 0) (Var 1) E))
 (matrix:derives G (ArithmeticRelativeHornActions.matrix app (syntax_table O) (Succ (syntax_bound O)) (normal_table O) (R.carrier O) x)):
 derives G (physical (up_parameters 15 O) s v E (Var 4) (Var 9)).
Proof.
 pose proof (projections G O (normal_table O) x matrix) as rows.
 eapply (formed G (up_parameters 15 O) P s v q (Var 0) (Var 1) E (Var 3));[exact h|exact credit|exact env|
 exact (and_left _ _ _ rows)|exact (and_right _ _ _ rows)].
Defined.
Definition original_premise G O Lt j T x (model:derives G (conditions (up_parameters 15 O)))
 (stage:derives G (R.state (up_parameters 15 O) j T (up 15 Lt)))
 (matrix:derives G (ArithmeticRelativeHornActions.matrix app (syntax_table O) (Succ (syntax_bound O)) Lt (R.carrier O) x))
 i op xs (hi:i<length (ArithmeticRelativeHornSyntax.recursive app)) (head:nth i (ArithmeticRelativeHornSyntax.recursive app) Zero=invoke op xs):
 derives G (ArithmeticCheckerFacts.fact (up 15 (normal_table O)) (up 15 (R.carrier O)) op xs).
Proof.
 pose proof (ArithmeticRelativeHornArguments.recursive_premise G app (syntax_table O) (Succ (syntax_bound O)) Lt (R.carrier O) x
   i op xs hi head matrix) as old.
 apply and_intro;[exact (and_left _ _ _ old)|eapply ArithmeticPositiveMonotonicity.use_included;
 [exact (R.original_rows _ _ _ _ _ model stage)|exact (and_left _ _ _ old)|exact (and_right _ _ _ old)]].
Defined.
Definition descent G O P s v q E Lt j T x
 (h:H0.requirements G (up_parameters 15 O) s v)
 (credit:derives G (Le q (bound s))) (env:derives G (aligned (up_parameters 15 O) P s v q (Var 0) (Var 1) E))
 (stage:derives G (R.state (up_parameters 15 O) j T (up 15 Lt)))
 (matrix:derives G (ArithmeticRelativeHornActions.matrix app (syntax_table O) (Succ (syntax_bound O)) Lt (R.carrier O) x)):
 derives G (physical (up_parameters 15 O) s v E (Var 4) (Var 9)).
Proof.
 pose (get:=original_premise G O Lt j T x (H0.original h) stage matrix).
 eapply (formed G (up_parameters 15 O) P s v q (Var 0) (Var 1) E (Var 3));[exact h|exact credit|exact env| |].
 - exact (get 1 ty [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl).
 - exact (get 3 ty [Var 0;Var 1;Var 4;sort (Var 9)] ltac:(cbn;lia) eq_refl).
Defined.
(** The normalized application also carries formation and normality of the
    substituted result, in recursive fields 5 and 6 of the same matrix. *)
Definition classifier G O P s v q E Lt j T x
 (h:H0.requirements G (up_parameters 15 O) s v)
 (credit:derives G (Le q (bound s))) (env:derives G (aligned (up_parameters 15 O) P s v q (Var 0) (Var 1) E))
 (stage:derives G (R.state (up_parameters 15 O) j T (up 15 Lt)))
 (matrix:derives G (ArithmeticRelativeHornActions.matrix app (syntax_table O) (Succ (syntax_bound O)) Lt (R.carrier O) x)):
 derives G (physical (up_parameters 15 O) s v E (Var 6) (Var 11)).
Proof.
 pose (get:=original_premise G O Lt j T x (H0.original h) stage matrix).
 eapply (collect G (K s) (interpretation s) _ (Var 0) (Var 1));[exact (ArithmeticFusedCapturedNumerics.worker_conditions _ _ _ (H0.started h))|].
 eapply I.total_for;eapply (prepare false G (up_parameters 15 O) P s v q (Var 0) (Var 1) E Zero);[exact h|exact credit|exact env| |].
 - exact (get 6 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [Var 0;Var 6] ltac:(cbn;lia) eq_refl).
 - exact (get 5 ty [Var 0;Var 1;Var 6;sort (Var 11)] ltac:(cbn;lia) eq_refl).
Defined.
End ArithmeticFusedPrepaidHiddenDomain.
Print Assumptions ArithmeticFusedPrepaidHiddenDomain.row.
Print Assumptions ArithmeticFusedPrepaidHiddenDomain.descent.
Print Assumptions ArithmeticFusedPrepaidHiddenDomain.classifier.
