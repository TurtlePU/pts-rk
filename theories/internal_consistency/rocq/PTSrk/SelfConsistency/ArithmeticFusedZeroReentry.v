(** Return an observed zero-rank domain replacement to a smaller binder
    worker. Raw replacement is recomputed from the original scoped inputs.
    Its small output agrees with the observed one independently of the
    observing worker's carrier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticFactTransport
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal ArithmeticTypedEnvironmentSyntax
 ArithmeticHereditaryProgram ArithmeticRawReplacementProgram ArithmeticRawReplacementCarrier ArithmeticRawReplacementFunctionality
 ArithmeticUniformRawReplacement ArithmeticUniformRawTransfer ArithmeticRawNormalRecoverySyntax ArithmeticRawNormalRecovery
 ArithmeticJointApplicationBounds ArithmeticFusedZeroReplaySyntax ArithmeticFusedZeroReplay ArithmeticWorkerBodyZeroProjection.
Module ArithmeticFusedZeroReentry.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition size:=ArithmeticUniformRawReplacement.size.
Definition scope_limit A:=invoke Scope [A;size A].
Definition reserve N A:=And (Le (size A) (syntax_bound N))
 (And (Le (ArithmeticJointApplicationBounds.limit (size A)) (worker_bound N))
 (Le (ArithmeticRawNormalRecoverySyntax.limit (scope_limit A)) (normal_bound N))).
Definition inputs S N A n k E t v:=And (conditions S) (And (conditions N)
 (And (ArithmeticUniformRawReplacement.inputs (syntax_bound S) (syntax_table S) (worker_bound S) (worker_table S) A n k E t)
 (And (replaced S Zero n E t v) (And (ArithmeticHereditaryNormalSyntax.environment S n E) (And (reserve N A)
 (And (Le (syntax_bound N) (syntax_bound S)) (Le (worker_bound N) (worker_bound S)))))))).
Lemma size_rename A f:rename_term f (size A)=size (rename_term f A).
Proof. apply ArithmeticUniformRawReplacement.size_rename. Qed.
Lemma scope_limit_rename A f:rename_term f (scope_limit A)=scope_limit (rename_term f A).
Proof. unfold scope_limit;rewrite ArithmeticCallSyntax.invoke_rename;cbn [map];rewrite size_rename;reflexivity. Qed.
Lemma reserve_rename N A f:rename_formula f (reserve N A)=reserve (rename_parameters f N) (rename_term f A).
Proof. unfold reserve;cbn [rename_formula];rewrite ArithmeticJointApplicationBounds.limit_rename,
 ArithmeticRawNormalRecoverySyntax.limit_rename,scope_limit_rename,size_rename;reflexivity. Qed.
Lemma inputs_rename S N A n k E t v f:rename_formula f (inputs S N A n k E t v)=
 inputs (rename_parameters f S) (rename_parameters f N) (rename_term f A) (rename_term f n) (rename_term f k)
 (rename_term f E) (rename_term f t) (rename_term f v).
Proof. unfold inputs;cbn [rename_formula];rewrite !conditions_rename,ArithmeticUniformRawReplacement.inputs_rename,
 replaced_rename,ArithmeticHereditaryNormalSyntax.environment_rename,reserve_rename;reflexivity. Qed.
Definition compare_raw G S N A n k E t v U T u (H:derives G (inputs S N A n k E t v))
 (MU:derives G (ArithmeticFusedZeroReplaySyntax.raw_model S (worker_bound S) U))
 (MT:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (size A) T))
 (F:derives G (ArithmeticFusedZeroReplaySyntax.raw (size A) T n E t u)) : derives G (Eq u v).
Proof.
 pose proof (and_left _ _ _ H) as MS. pose proof (and_left _ _ _ (and_right _ _ _ H)) as MN.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H)))) as RV.
 assert (C:derives G (reserve N A)) by (eapply and_left;do 5 eapply and_right;exact H).
 eapply (ArithmeticRawReplacementFunctionality.replacement_unique G _ _ _ U n E t u v);
 [exact (original_model G S MS)|exact MU| |exact (ArithmeticWorkerBodyZeroProjection.project G _ _ _ _ U n E t v
   (worker_model G S MS) MU RV)].
 eapply ArithmeticRawReplacementCarrier.two_model_fact;
 [eapply transitive;[apply ArithmeticJointApplicationBounds.node_cover|eapply transitive;[apply ArithmeticJointApplicationBounds.output_cover|
 eapply transitive;[eapply and_left;eapply and_right;exact C|do 7 eapply and_right;exact H]]]|
 eapply and_left;do 6 eapply and_right;exact H|exact (original_model G N MN)|exact (original_model G S MS)|exact MT|exact MU|exact F].
Defined.
Definition with_output G S N A n k E t v U T u (H:derives G (inputs S N A n k E t v))
 (MU:derives G (ArithmeticFusedZeroReplaySyntax.raw_model S (worker_bound S) U))
 (MT:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (size A) T))
 (BU:derives G (Le u (size A)))
 (F:derives G (ArithmeticFusedZeroReplaySyntax.raw (size A) T n E t u))
 (SC:derives G (fact (syntax_table N) (Succ (syntax_bound N)) Scope [n;u])) : derives G (replaced N Zero n E t v).
Proof.
 pose proof (compare_raw _ _ _ _ _ _ _ _ _ _ _ _ H MU MT F) as EQ.
 pose proof (and_left _ _ _ H) as MS. pose proof (and_left _ _ _ (and_right _ _ _ H)) as MN.
 assert (D:derives G (ArithmeticUniformRawReplacement.inputs (syntax_bound S) (syntax_table S) (worker_bound S)
  (worker_table S) A n k E t)) by (eapply and_left;do 2 eapply and_right;exact H).
 assert (C:derives G (reserve N A)) by (eapply and_left;do 5 eapply and_right;exact H).
 assert (NV:derives G (normal S n v)) by (eapply ArithmeticHereditaryNormal.replace_normal;
  [exact MS|eapply and_left;do 3 eapply and_right;exact H|eapply and_left;do 4 eapply and_right;exact H]).
 assert (NU:derives G (normal N n u)).
 { eapply (ArithmeticRawNormalRecovery.recover _ true);[exact (normal_model _ _ MS)|exact (original_model _ _ MN)|
   exact (normal_model _ _ MN)|do 2 eapply and_right;exact C| |exact SC|].
   - eapply ArithmeticFactTransport.transport;[|exact NV];split;[apply eq_reflexivity|split;[apply symmetry;exact EQ|exact tt]].
   - apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
     apply ArithmeticStructuralCallBounds.pair_monotone;[eapply and_left;do 4 eapply and_right;exact D|].
     apply ArithmeticStructuralCallBounds.pair_monotone;[exact BU|apply reflexive]. }
 eapply ArithmeticFactTransport.transport;[|exact (ArithmeticFusedZeroReplay.replay _ N (size A) T t n E u MN MT
  (and_left _ _ _ (and_right _ _ _ C)) F NU)].
 do 4 (split;[apply eq_reflexivity|]);split;[exact EQ|exact tt].
Defined.
Definition with_tables G S N A n k E t v U T (H:derives G (inputs S N A n k E t v))
 (MU:derives G (ArithmeticFusedZeroReplaySyntax.raw_model S (worker_bound S) U))
 (MT:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (size A) T)) : derives G (replaced N Zero n E t v).
Proof.
 assert (C:derives G (reserve N A)) by (eapply and_left;do 5 eapply and_right;exact H).
 pose proof (and_left _ _ _ (and_right _ _ _ H)) as MN.
 pose proof (ArithmeticUniformRawTransfer.total G _ _ _ _ A (syntax_bound N) (syntax_table N) (size A) T n k E t
  (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H))) (original_model G N MN) MT (and_left _ _ _ C) (reflexive G _)) as EX.
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite inputs_rename in PH.
 pose proof (renaming _ _ Datatypes.S MU) as PU;unfold ArithmeticFusedZeroReplaySyntax.raw_model in PU;rewrite ArithmeticRawReplacementProgram.model_rename in PU.
 pose proof (renaming _ _ Datatypes.S MT) as PT;unfold ArithmeticFusedZeroReplaySyntax.raw_model in PT;rewrite ArithmeticRawReplacementProgram.model_rename in PT;cbn [rename_term] in PT;rewrite size_rename in PT.
 eapply ex_elim;[exact EX|]. unfold shift_formula;rewrite replaced_rename.
 eapply (with_output _ (rename_parameters Datatypes.S S) (rename_parameters Datatypes.S N) (shift_term A) _ (shift_term k) _ _ _ (shift_term U) (shift_term T) (Var 0));
 [relax PH|relax PU|relax PT|unfold shift_term;rewrite <-size_rename;eapply and_left;apply here|
  unfold shift_term;rewrite <-size_rename;eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here].
Defined.
Definition with_large G S N A n k E t v U (H:derives G (inputs S N A n k E t v))
 (MU:derives G (ArithmeticFusedZeroReplaySyntax.raw_model S (worker_bound S) U)) : derives G (replaced N Zero n E t v).
Proof.
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite inputs_rename in PH.
 pose proof (renaming _ _ Datatypes.S MU) as PU;unfold ArithmeticFusedZeroReplaySyntax.raw_model in PU;rewrite ArithmeticRawReplacementProgram.model_rename in PU.
 eapply ex_elim;[exact (ArithmeticRawReplacementProgram.exists_model G (size A) (syntax_table N) (Succ (syntax_bound N)) (Succ (size A)))|].
 unfold shift_formula;rewrite replaced_rename.
 eapply (with_tables _ (rename_parameters Datatypes.S S) (rename_parameters Datatypes.S N) (shift_term A) _ (shift_term k) _ _ _ (shift_term U) (Var 0));
 [relax PH|relax PU|unfold ArithmeticFusedZeroReplaySyntax.raw_model,shift_term;rewrite <-size_rename;eapply and_right;apply here].
Defined.
Definition recover G S N A n k E t v (H:derives G (inputs S N A n k E t v)):derives G (replaced N Zero n E t v).
Proof.
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite inputs_rename in PH.
 eapply ex_elim;[exact (ArithmeticRawReplacementProgram.exists_model G (worker_bound S) (syntax_table S) (Succ (syntax_bound S)) (Succ (worker_bound S)))|].
 unfold shift_formula;rewrite replaced_rename.
 eapply (with_large _ (rename_parameters Datatypes.S S) (rename_parameters Datatypes.S N) (shift_term A) _ (shift_term k) _ _ _ (Var 0));
 [relax PH|eapply and_right;apply here].
Defined.
End ArithmeticFusedZeroReentry.
Print Assumptions ArithmeticFusedZeroReentry.recover.
