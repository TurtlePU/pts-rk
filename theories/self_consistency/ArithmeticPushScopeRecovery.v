(** Scope for an actual accepted beta environment. Construct a scoped witness
    in helper models, identify it by original Push functionality, then recover
    the literal scope in a prescribed target. Helpers are eliminated. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments ArithmeticFiniteSetActions
 ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticFactTransport
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryCarrier ArithmeticIdentityModelSyntax
 ArithmeticIdentityEnvironmentSyntax ArithmeticElementaryIdentityModels ArithmeticVariableListBounds
 ArithmeticSingleEnvironmentSyntax ArithmeticSingleEnvironmentBounds ArithmeticSingleEnvironmentConstruction
 ArithmeticPushEnvironmentFunctionality ArithmeticPolynomialEnvironmentScopeRecovery.
Module ArithmeticPushScopeRecovery.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Definition original B V n:=Add B (Add V (ArithmeticVariableListBounds.limit n)).
Definition worker B V n:=ArithmeticSingleEnvironmentBounds.limit (original B V n).
Lemma original_rename B V n f : rename_term f (original B V n)=original (rename_term f B) (rename_term f V) (rename_term f n).
Proof. unfold original;cbn [rename_term];rewrite ArithmeticVariableListBounds.limit_rename;reflexivity. Qed.
Lemma worker_rename B V n f : rename_term f (worker B V n)=worker (rename_term f B) (rename_term f V) (rename_term f n).
Proof. unfold worker;rewrite ArithmeticSingleEnvironmentBounds.limit_rename,original_rename;reflexivity. Qed.
Definition source_syntax G B V n : derives G (Le B (original B V n)).
Proof. apply extend_right. Defined.
Definition source_worker G B V n : derives G (Le V (worker B V n)).
Proof. eapply transitive;[eapply transitive;[apply extend_right|apply extend_left]|apply ArithmeticSingleEnvironmentBounds.source_capacity]. Defined.
Definition identity_capacity G B V n : derives G (Le (ArithmeticVariableListBounds.limit n) (original B V n)).
Proof. eapply transitive;apply extend_left. Defined.
Definition result W T n E:=ArithmeticHereditaryFacts.fact T (Succ W) EnvScope [n;Succ n;E].
Lemma result_rename W T n E f : rename_formula f (result W T n E)=result (rename_term f W) (rename_term f T) (rename_term f n) (rename_term f E).
Proof. unfold result;rewrite ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Definition identify G K S H D Q n u E
 (MS:derives G (model K S (Succ K)))
 (MH:derives G (ArithmeticHereditaryFacts.model K S (Succ K) H (Succ K)))
 (MQ:derives G (ArithmeticHereditaryFacts.model D S (Succ K) Q (Succ D)))
 (CD:derives G (Le (ArithmeticSingleEnvironmentBounds.limit K) D))
 (HI:derives G (ArithmeticIdentityEnvironmentSyntax.certificate K H n))
 (SU:derives G (fact S (Succ K) Scope [n;u]))
 (HP:derives G (ArithmeticHereditaryFacts.fact Q (Succ D) Push [Zero;n;u;E])) : derives G (result D Q n E).
Proof.
 pose proof (ArithmeticSingleEnvironmentConstruction.from_identity G K D S H Q n u MS MH MQ CD HI SU) as HC.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite model_rename in PS.
 pose proof (renaming _ _ Datatypes.S MQ) as PQ;rewrite ArithmeticHereditaryFacts.model_rename in PQ.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite ArithmeticHereditaryFacts.fact_rename in PP;cbn [map rename_term] in PP.
 eapply ex_elim;[exact HC|];unfold shift_formula;rewrite result_rename.
 match goal with |-derives ?C _=>assert (EQ:derives C (Eq (Var 0) (shift_term E))) by
 (eapply ArithmeticPushEnvironmentFunctionality.push_unique;
 [relax PS|relax PQ|eapply and_left;eapply and_right;apply here|relax PP]) end.
 eapply ArithmeticFactTransport.transport;[|eapply and_right;eapply and_right;apply here].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EQ|exact tt]]].
Defined.
Definition with_models G B R V U W T D Q n u E S H A
 (MR:derives G (model B R (Succ B)))
 (MU:derives G (ArithmeticHereditaryFacts.model V R (Succ B) U (Succ V)))
 (MT:derives G (model W T (Succ W)))
 (MQ:derives G (ArithmeticHereditaryFacts.model D T (Succ W) Q (Succ D)))
 (CS:derives G (Le (ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit D) W))
 (CH:derives G (Le (query EnvScope [n;Succ n;E]) D))
 (SU:derives G (fact R (Succ B) Scope [n;u]))
 (HP:derives G (ArithmeticHereditaryFacts.fact U (Succ V) Push [Zero;n;u;E]))
 (HI:derives G (ArithmeticIdentityModelSyntax.point (original B V n) S H n))
 (MA:derives G (ArithmeticHereditaryFacts.model (worker B V n) S (Succ (original B V n)) A (Succ (worker B V n)))) :
 derives G (result D Q n E).
Proof.
 assert (MS:derives G (model (original B V n) S (Succ (original B V n)))) by (eapply and_left;exact HI).
 assert (PS:derives G (fact S (Succ (original B V n)) Scope [n;u])) by
 (eapply ArithmeticModelCarrier.original_fact;[apply source_syntax|exact MR|exact MS|exact SU]).
 assert (PP:derives G (ArithmeticHereditaryFacts.fact A (Succ (worker B V n)) Push [Zero;n;u;E])) by
 (eapply ArithmeticHereditaryCarrier.two_model_fact;[apply source_worker|apply source_syntax|exact MR|exact MS|exact MU|exact MA|exact HP]).
 eapply ArithmeticPolynomialEnvironmentScopeRecovery.recover;[exact MS|exact MA|exact MT|exact MQ|exact CS| |exact CH].
 eapply identify;[exact MS|eapply and_left;eapply and_right;exact HI|exact MA|apply reflexive|
 do 2 eapply and_right;exact HI|exact PS|exact PP].
Defined.
Definition with_identity G B R V U W T D Q n u E S H
 (MR:derives G (model B R (Succ B)))
 (MU:derives G (ArithmeticHereditaryFacts.model V R (Succ B) U (Succ V)))
 (MT:derives G (model W T (Succ W)))
 (MQ:derives G (ArithmeticHereditaryFacts.model D T (Succ W) Q (Succ D)))
 (CS:derives G (Le (ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit D) W))
 (CH:derives G (Le (query EnvScope [n;Succ n;E]) D))
 (SU:derives G (fact R (Succ B) Scope [n;u]))
 (HP:derives G (ArithmeticHereditaryFacts.fact U (Succ V) Push [Zero;n;u;E]))
 (HI:derives G (ArithmeticIdentityModelSyntax.point (original B V n) S H n)) : derives G (result D Q n E).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ Datatypes.S MU) as PU;rewrite ArithmeticHereditaryFacts.model_rename in PU.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT.
 pose proof (renaming _ _ Datatypes.S MQ) as PQ;rewrite ArithmeticHereditaryFacts.model_rename in PQ.
 pose proof (renaming _ _ Datatypes.S CS) as PC;cbn [rename_formula] in PC;rewrite ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit_rename in PC.
 pose proof (renaming _ _ Datatypes.S CH) as PH;cbn [rename_formula] in PH;unfold query in PH;rewrite invoke_rename in PH;cbn [map rename_term] in PH.
 pose proof (renaming _ _ Datatypes.S SU) as PS;rewrite fact_rename in PS;cbn [map rename_term] in PS.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite ArithmeticHereditaryFacts.fact_rename in PP;cbn [map rename_term] in PP.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite ArithmeticIdentityModelSyntax.point_rename,original_rename in PI.
 pose proof (ArithmeticHereditaryFacts.exists_model G (worker B V n) S (Succ (original B V n)) (Succ (worker B V n))) as HX.
 unfold BEx,shift_term in HX;cbn [rename_term] in HX;rewrite worker_rename,original_rename in HX.
 eapply ex_elim;[exact HX|];clear HX;unfold shift_formula;rewrite result_rename.
 eapply with_models;[relax PR|relax PU|relax PT|relax PQ|relax PC|relax PH|relax PS|relax PP|relax PI|eapply and_right;apply here].
Defined.
Definition recover G B R V U W T D Q n u E
 (MR:derives G (model B R (Succ B)))
 (MU:derives G (ArithmeticHereditaryFacts.model V R (Succ B) U (Succ V)))
 (MT:derives G (model W T (Succ W)))
 (MQ:derives G (ArithmeticHereditaryFacts.model D T (Succ W) Q (Succ D)))
 (CS:derives G (Le (ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit D) W))
 (CH:derives G (Le (query EnvScope [n;Succ n;E]) D))
 (SU:derives G (fact R (Succ B) Scope [n;u]))
 (HP:derives G (ArithmeticHereditaryFacts.fact U (Succ V) Push [Zero;n;u;E])) : derives G (result D Q n E).
Proof.
 pose proof (push 2 (capacity (Succ (original B V n))) G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 2 (capacity (Succ (original B V n))) G _ MU) as PU;unfold raise in PU;rewrite ArithmeticHereditaryFacts.model_rename in PU.
 pose proof (push 2 (capacity (Succ (original B V n))) G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 2 (capacity (Succ (original B V n))) G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticHereditaryFacts.model_rename in PQ.
 pose proof (push 2 (capacity (Succ (original B V n))) G _ CS) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit_rename in PC.
 pose proof (push 2 (capacity (Succ (original B V n))) G _ CH) as PH;unfold raise,query in PH;cbn [rename_formula] in PH;rewrite invoke_rename in PH;cbn [map rename_term] in PH.
 pose proof (push 2 (capacity (Succ (original B V n))) G _ SU) as PS;unfold raise in PS;rewrite fact_rename in PS;cbn [map rename_term] in PS.
 pose proof (push 2 (capacity (Succ (original B V n))) G _ HP) as PP;unfold raise in PP;rewrite ArithmeticHereditaryFacts.fact_rename in PP;cbn [map rename_term] in PP.
 pose proof (ArithmeticElementaryIdentityModels.construct G n (original B V n) (identity_capacity G B V n)) as HX.
 unfold ArithmeticIdentityModelSyntax.package in HX;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HX];clear HX.
 unfold raise;rewrite result_rename.
 eapply with_identity;[relax PR|relax PU|relax PT|relax PQ|relax PC|relax PH|relax PS|relax PP|].
 unfold up;rewrite <-original_rename;apply here.
Defined.
End ArithmeticPushScopeRecovery.
Print Assumptions ArithmeticPushScopeRecovery.recover.
