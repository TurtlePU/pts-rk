(** Closed EA offset totality with the completion and auxiliary finite models
    constructed internally. The original source model remains an explicit input. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
  ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFiniteSetActions ArithmeticCheckerFacts ArithmeticOriginalModelExistence
  ArithmeticClauseAssignments ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticOffsetShiftProgram ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftTotalitySyntax ArithmeticOffsetShiftTotality ArithmeticOffsetShiftModelSyntax.
Module ArithmeticOffsetShiftModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticOffsetShiftEnvelopes.ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftModelSyntax.ArithmeticOffsetShiftModelSyntax.
Definition uniform_total G B S W R T
 (MS:derives G (ArithmeticCheckerFacts.model B S (Succ B)))
 (MR:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (MT:derives G (ArithmeticOffsetShiftProgram.model W R (Succ W) T (Succ W)))
 (HC:derives G (Le (limit B) W)) : derives G (uniform B S W T).
Proof.
 pose proof (push 2 B G _ MS) as PS;unfold raise in PS;rewrite ArithmeticCheckerFacts.model_rename in PS.
 pose proof (push 2 B G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (push 2 B G _ MT) as PT;unfold raise in PT;rewrite ArithmeticOffsetShiftProgram.model_rename in PT.
 pose proof (push 2 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 unfold uniform;apply ArithmeticBoundedQuantifierBlocks.introduce.
 assert (HD:derives (context 2 B G) (Le (Var 1) (up 2 B))) by (apply ArithmeticClauseAssignments.variable_bound;repeat constructor).
 pose proof (ArithmeticOffsetShiftTotality.all_total _ _ _ _ _ _ (Var 1) PS PR PT PC HD) as H.
 pose proof (all_elim _ _ (Var 0) H) as K;rewrite ArithmeticOffsetShiftTotalitySyntax.property_inst in K;exact K.
Defined.
Definition from_original G B S W R
 (MS:derives G (ArithmeticCheckerFacts.model B S (Succ B)))
 (MR:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (BR:derives G (Le R (capacity (Succ W))))
 (HC:derives G (Le (limit B) W)) : derives G (package B S W).
Proof.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite ArithmeticCheckerFacts.model_rename in PS.
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (renaming _ _ Datatypes.S BR) as PB;cbn [rename_formula] in PB.
 pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 eapply ex_elim;[exact (ArithmeticOffsetShiftProgram.exists_model G W R (Succ W) (Succ W))|].
 unfold shift_formula;rewrite package_rename.
 eapply introduce;[relax PB|eapply and_left;apply here|].
 apply and_intro;[relax PR|apply and_intro;[eapply and_right;apply here|]].
 eapply uniform_total;[relax PS|relax PR|eapply and_right;apply here|relax PC].
Defined.
Definition construct G B S W
 (MS:derives G (ArithmeticCheckerFacts.model B S (Succ B)))
 (HC:derives G (Le (limit B) W)) : derives G (package B S W).
Proof.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite ArithmeticCheckerFacts.model_rename in PS.
 pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G W (Succ W))|].
 unfold shift_formula;rewrite package_rename.
 eapply from_original;[relax PS|eapply and_right;apply here|eapply and_left;apply here|relax PC].
Defined.
Definition elementary G B S (MS:derives G (ArithmeticCheckerFacts.model B S (Succ B))) : derives G (package B S (limit B)).
Proof. apply construct;[exact MS|apply reflexive]. Defined.
Definition universal : derives [] (All (All (Imp (ArithmeticCheckerFacts.model (Var 1) (Var 0) (Succ (Var 1)))
 (package (Var 1) (Var 0) (limit (Var 1)))))).
Proof. apply all_intro,all_intro,imp_intro,elementary,here. Defined.
End ArithmeticOffsetShiftModels.
Print Assumptions ArithmeticOffsetShiftModels.construct.
Print Assumptions ArithmeticOffsetShiftModels.elementary.
Print Assumptions ArithmeticOffsetShiftModels.universal.
