(** Compare arbitrary finite direct-offset observations of the same scoped
    source. The two observers need no predetermined ordering. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticPrefixRules ArithmeticPositiveMonotonicity ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier
 ArithmeticRelativeModelCarrier ArithmeticFactTransport ArithmeticOffsetShiftProgram ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin
 ArithmeticTypingOffsetOperations ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetSubstitutionWitnesses ArithmeticOffsetScopedFunctionality.
Module ArithmeticFusedFutureCrossOffset.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module P:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module O:=ArithmeticTypingOffsetOperations.ArithmeticTypingOffsetOperations.
Module U:=ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.
Local Abbreviation sub:=P.substitutions.
Local Abbreviation sc:=ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation off Q n t u:=(ArithmeticTypingOffsetOrigin.offset Q Zero n t u).
Local Abbreviation wf:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation b:=P.offset_bound.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition extend G P0 Q d t v (M:derives G (wf P0)) (N:derives G (wf Q)) (B:derives G (Le (b P0) (b Q))) (V:derives G (off P0 d t v)):derives G (off Q d t v).
Proof.
 pose proof (ArithmeticSuccessorDeductions.successor_monotone _ _ _ B) as ss.
 pose proof (ArithmeticModelCarrier.original_included _ _ _ _ _ B (O.offset_original _ _ M) (O.offset_original _ _ N)) as orig.
 pose proof (ArithmeticRelativeModelCarrier.included_models G ArithmeticOffsetShiftProgram.program (b P0) (b Q) _ _ _ _ _ _ B ss orig (O.offset_model _ _ M) (O.offset_model _ _ N)) as table.
 apply and_intro;[eapply transitive;[eapply and_left;exact V|exact ss]|eapply ArithmeticPositiveMonotonicity.use_included;[exact table|eapply and_left;exact V|eapply and_right;exact V]].
Defined.
Definition start P0 Q n d t:=And (wf P0) (And (wf Q) (And (Le d (U.source_bound (sub P0))) (And (Le d (U.source_bound (sub Q))) (And (sc P0 n t) (sc Q n t))))).
Lemma start_ren P0 Q n d t f:rename_formula f (start P0 Q n d t)=start (P.rename_parameters f P0) (P.rename_parameters f Q) (rename_term f n) (rename_term f d) (rename_term f t).
Proof. unfold start;cbn [rename_formula];rewrite !ArithmeticTypingOffsetSetup.conditions_rename,!ArithmeticTypingOffsetOrigin.type_scope_rename;reflexivity. Qed.
Definition agree G P0 Q n d t u v (H:derives G (start P0 Q n d t)) (U0:derives G (off P0 d t u)) (V:derives G (off Q d t v)):derives G (Eq u v).
Proof.
 assert (M:derives G (wf P0)) by (field H). assert (N:derives G (wf Q)) by (field H).
 eapply or_elim;[exact (ArithmeticDiscreteOrder.compare _ (b P0) (b Q))| |].
 - eapply (ArithmeticOffsetScopedFunctionality.unique _ (sub Q) n Zero d t);[apply under;exact (ArithmeticTypingOffsetModels.substitution_conditions _ _ N)|apply under;field H|apply zero|apply under;field H| |apply under;exact V].
   eapply (extend _ P0 Q);[apply under;exact M|apply under;exact N|apply here|apply under;exact U0].
 - eapply (ArithmeticOffsetScopedFunctionality.unique _ (sub P0) n Zero d t);[apply under;exact (ArithmeticTypingOffsetModels.substitution_conditions _ _ M)|apply under;field H|apply zero|apply under;field H|apply under;exact U0|].
   eapply (extend _ Q P0);[apply under;exact N|apply under;exact M|apply ArithmeticCallBounds.forget_successor,here|apply under;exact V].
Defined.
Definition transfer G P0 Q n d t u (H:derives G (start P0 Q n d t)) (U0:derives G (off P0 d t u)):derives G (off Q d t u).
Proof. pose proof (renaming _ _ Datatypes.S H) as HH;rewrite start_ren in HH. pose proof (renaming _ _ Datatypes.S U0) as UU;rewrite ArithmeticTypingOffsetOrigin.offset_rename in UU.
 eapply ex_elim;[exact (ArithmeticOffsetSubstitutionWitnesses.construct_one _ (sub Q) n Zero d t (ArithmeticTypingOffsetModels.substitution_conditions _ Q ltac:(field H)) ltac:(field H) (zero _ _) ltac:(field H))|].
 unfold shift_formula;rewrite ArithmeticTypingOffsetOrigin.offset_rename;eapply ArithmeticFactTransport.transport;[|eapply and_right;apply here].
 do 3 (split;[apply eq_reflexivity|]);split;[apply symmetry;eapply agree;[apply under;exact HH|apply under;exact UU|eapply and_right;apply here]|exact tt].
Defined.
End ArithmeticFusedFutureCrossOffset.
Print Assumptions ArithmeticFusedFutureCrossOffset.agree.
Print Assumptions ArithmeticFusedFutureCrossOffset.transfer.
