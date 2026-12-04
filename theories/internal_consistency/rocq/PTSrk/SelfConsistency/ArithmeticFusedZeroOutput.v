(** All rank-zero replacement outputs share a bound from their scoped inputs.
    A small raw witness is constructed and compared with the actual worker.
    Neither normality of the environment nor a bound on the output is used. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticRawReplacementProgram ArithmeticRawReplacementCarrier ArithmeticRawReplacementFunctionality ArithmeticUniformRawReplacement
 ArithmeticUniformRawTransfer ArithmeticWorkerBodyZeroSyntax ArithmeticWorkerBodyZeroProjection ArithmeticFusedZeroReplaySyntax ArithmeticFusedZeroReentry.
Module ArithmeticFusedZeroOutput.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition size:=ArithmeticUniformRawReplacement.size.
Definition input S A n k E t v:=And (ArithmeticUniformRawReplacement.inputs (syntax_bound S) (syntax_table S)
 (worker_bound S) (worker_table S) A n k E t) (And (replaced S Zero n E t v)
 (And (Le (size A) (syntax_bound S)) (Le (size A) (worker_bound S)))).
Lemma input_rename S A n k E t v f:rename_formula f (input S A n k E t v)=
 input (rename_parameters f S) (rename_term f A) (rename_term f n) (rename_term f k)
 (rename_term f E) (rename_term f t) (rename_term f v).
Proof. unfold input,size;cbn [rename_formula];rewrite ArithmeticUniformRawReplacement.inputs_rename,replaced_rename,
 ArithmeticUniformRawReplacement.size_rename;reflexivity. Qed.
Definition tables G S A n k E t v T U (H:derives G (input S A n k E t v))
 (MT:derives G (ArithmeticFusedZeroReplaySyntax.raw_model S (size A) T))
 (MU:derives G (ArithmeticFusedZeroReplaySyntax.raw_model S (worker_bound S) U)):derives G (Le v (size A)).
Proof.
 pose proof (and_left _ _ _ H) as D.
 pose proof (and_left _ _ _ (and_right _ _ _ H)) as V.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H))) as CS.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H))) as CW.
 pose proof (and_left _ _ _ D) as MS. pose proof (and_left _ _ _ (and_right _ _ _ D)) as MW.
 pose proof (ArithmeticWorkerBodyZeroProjection.project G _ _ _ _ U n E t v MW MU V) as RV.
 pose proof (ArithmeticUniformRawTransfer.total G _ _ _ _ A (syntax_bound S) (syntax_table S) (size A) T n k E t
   D MS MT CS (reflexive G _)) as EX.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite model_rename in PS;cbn [rename_term] in PS.
 pose proof (renaming _ _ Datatypes.S MT) as PT;unfold ArithmeticFusedZeroReplaySyntax.raw_model in PT;
   rewrite ArithmeticRawReplacementProgram.model_rename in PT;cbn [rename_term] in PT.
 pose proof (renaming _ _ Datatypes.S MU) as PU;unfold ArithmeticFusedZeroReplaySyntax.raw_model in PU;
   rewrite ArithmeticRawReplacementProgram.model_rename in PU;cbn [rename_term] in PU.
 pose proof (renaming _ _ Datatypes.S RV) as PV;unfold ArithmeticWorkerBodyZeroSyntax.raw in PV;rewrite ArithmeticRawReplacementProgram.fact_rename in PV;cbn [map rename_term] in PV.
 pose proof (renaming _ _ Datatypes.S CW) as PW;cbn [rename_formula] in PW.
 eapply ex_elim;[exact EX|]. unfold shift_formula;cbn [rename_formula].
 eapply left_equality;[|eapply and_left;apply here].
 eapply ArithmeticRawReplacementFunctionality.replacement_unique;
 [apply under;exact PS|apply under;exact PU| |apply under;exact PV].
 eapply ArithmeticRawReplacementCarrier.two_model_fact;
 [apply under;exact PW|apply reflexive|apply under;exact PS|apply under;exact PS|
  apply under;exact PT|apply under;exact PU|eapply and_left;eapply and_right;apply here].
Defined.
Definition large G S A n k E t v U (H:derives G (input S A n k E t v))
 (Umodel:derives G (ArithmeticFusedZeroReplaySyntax.raw_model S (worker_bound S) U)):derives G (Le v (size A)).
Proof.
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite input_rename in PH.
 pose proof (renaming _ _ Datatypes.S Umodel) as PU;unfold ArithmeticFusedZeroReplaySyntax.raw_model in PU;
 rewrite ArithmeticRawReplacementProgram.model_rename in PU.
 eapply ex_elim;[exact (ArithmeticRawReplacementProgram.exists_model G (size A) (syntax_table S) (Succ (syntax_bound S)) (Succ (size A)))|].
 unfold shift_formula,size;cbn [rename_formula];rewrite ArithmeticUniformRawReplacement.size_rename.
 eapply (tables _ (rename_parameters Datatypes.S S) (shift_term A) _ (shift_term k) _ _ _ (Var 0) (shift_term U));
 [relax PH|unfold ArithmeticFusedZeroReplaySyntax.raw_model,size,shift_term;rewrite <-ArithmeticUniformRawReplacement.size_rename;
 eapply and_right;apply here|relax PU].
Defined.
Definition bound G S A n k E t v (H:derives G (input S A n k E t v)):derives G (Le v (size A)).
Proof.
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite input_rename in PH.
 eapply ex_elim;[exact (ArithmeticRawReplacementProgram.exists_model G (worker_bound S) (syntax_table S) (Succ (syntax_bound S)) (Succ (worker_bound S)))|].
 unfold shift_formula,size;cbn [rename_formula];rewrite ArithmeticUniformRawReplacement.size_rename.
 eapply (large _ (rename_parameters Datatypes.S S) (shift_term A) _ (shift_term k) _ _ _ (Var 0));[relax PH|eapply and_right;apply here].
Defined.
End ArithmeticFusedZeroOutput.
Print Assumptions ArithmeticFusedZeroOutput.bound.
