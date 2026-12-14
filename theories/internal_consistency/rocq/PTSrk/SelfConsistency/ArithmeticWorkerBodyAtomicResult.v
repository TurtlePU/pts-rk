(** A compact original substitution and its simultaneous raw replacement
    determine the observed hereditary output at every admitted rank.
    The auxiliary models are chosen from the entering data alone. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticHereditaryFunctionality
 ArithmeticHereditaryCarrier ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts
 ArithmeticVariableListBounds ArithmeticElementaryIdentityExport ArithmeticIdentityEnvironmentSyntax ArithmeticFusedIdentityLimit
 ArithmeticRawSingleSubstitution ArithmeticSubstitutionModelRecovery ArithmeticRawReplacementProgram ArithmeticRawReplacementCarrier
 ArithmeticNormalEnvironmentBounds ArithmeticTermTowerBounds ArithmeticStructuralCallBounds ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCallSyntax ArithmeticBinaryConstructors
 ArithmeticScopeCarrier ArithmeticUniformRawReplacement ArithmeticUniformRawTransfer ArithmeticJointApplicationBounds ArithmeticFusedZeroReplaySyntax
 ArithmeticFusedZeroReplay ArithmeticWorkerBodyAtomicSyntax ArithmeticWorkerBodyAtomicFields ArithmeticWorkerBodyAtomicSubstitution
 ArithmeticWorkerBodyRankOneOrigin ArithmeticWorkerBodyRankOneResult ArithmeticWorkerBodySiblingOrigin ArithmeticOriginalModelExistence
 ArithmeticBoundedQuantifierBlocks ArithmeticFusedWorkerStep ArithmeticDigitSubstitution ArithmeticFactTransport ArithmeticFiniteSetActions ArithmeticScopeModelRecovery.

Module ArithmeticWorkerBodyAtomicResult.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticWorkerBodyAtomicSyntax.ArithmeticWorkerBodyAtomicSyntax.
Definition identity_limit:=ArithmeticVariableListBounds.limit.
Definition input_limit w:=Add (Succ w) (binary GExtend (identity_limit w) w).
Definition raw_limit w:=Add (ArithmeticUniformRawReplacement.size (input_limit w)) (Succ w).
Definition original_limit:=ArithmeticSubstitutionModelRecovery.size.
Definition push_limit w:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Push [Zero;w;w;input_limit w].
Definition scope_limit w:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [w;Succ w;input_limit w].
Definition result_limit w:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.SubstituteForm
 [Succ w;Zero;w;w;w;raw_limit w].
Definition reserve N w:=And (Le (identity_limit w) (worker_bound N)) (And (Le (original_limit w) (worker_bound N))
 (And (Le (ArithmeticJointApplicationBounds.limit (raw_limit w)) (worker_bound N)) (And (Le (push_limit w) (worker_bound N))
 (And (Le (scope_limit w) (worker_bound N)) (Le (result_limit w) (worker_bound N)))))).
Definition observed N r n t u v:=ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N))
 ArithmeticHereditaryProgram.SubstituteForm [r;Zero;n;t;u;v].
Definition inputs N w r n t u v:=And (conditions N) (And (reserve N w) (And (Le r w) (And (Le n w)
 (And (Le t w) (And (Le u w) (And (seen true N (Succ n) t) (And (seen false N n u) (observed N r n t u v)))))))).
Lemma id_rename w f:rename_term f (identity_limit w)=identity_limit (rename_term f w).
Proof. apply ArithmeticVariableListBounds.limit_rename. Qed.
Lemma input_rename w f:rename_term f (input_limit w)=input_limit (rename_term f w).
Proof. unfold input_limit;cbn [rename_term];rewrite ArithmeticBinaryConstructors.binary_rename,id_rename;reflexivity. Qed.
Lemma raw_rename w f:rename_term f (raw_limit w)=raw_limit (rename_term f w).
Proof. unfold raw_limit;cbn [rename_term];rewrite ArithmeticUniformRawReplacement.size_rename,input_rename;reflexivity. Qed.
Lemma orig_rename w f:rename_term f (original_limit w)=original_limit (rename_term f w).
Proof. apply ArithmeticSubstitutionModelRecovery.size_rename. Qed.
Lemma observed_rename N r n t u v f:rename_formula f (observed N r n t u v)=
 observed (rename_parameters f N) (rename_term f r) (rename_term f n) (rename_term f t) (rename_term f u) (rename_term f v).
Proof. unfold observed;rewrite ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Lemma reserve_rename N w f:rename_formula f (reserve N w)=reserve (rename_parameters f N) (rename_term f w).
Proof. unfold reserve,push_limit,scope_limit,result_limit,ArithmeticHereditaryProgram.query;cbn [rename_formula];
 rewrite id_rename,orig_rename,ArithmeticJointApplicationBounds.limit_rename,raw_rename,!ArithmeticCallSyntax.invoke_rename;
 cbn [map rename_term];rewrite !input_rename,raw_rename;reflexivity. Qed.
Lemma inputs_rename N w r n t u v f:rename_formula f (inputs N w r n t u v)=
 inputs (rename_parameters f N) (rename_term f w) (rename_term f r) (rename_term f n) (rename_term f t) (rename_term f u) (rename_term f v).
Proof. unfold inputs,seen;cbn [rename_formula];rewrite conditions_rename,reserve_rename,!fact_rename,observed_rename;reflexivity. Qed.

Local Ltac select p:=ArithmeticWorkerBodyRankOneResult.select_from p.
Local Ltac pair_bounds:=first [assumption|apply reflexive|apply zero|apply ArithmeticStructuralCallBounds.pair_monotone;[pair_bounds|pair_bounds]].
Definition raw_cover G w:derives G (Le (raw_limit w) (ArithmeticJointApplicationBounds.limit (raw_limit w))).
Proof. eapply transitive;[apply ArithmeticJointApplicationBounds.node_cover|apply ArithmeticJointApplicationBounds.output_cover]. Defined.
Definition syntax_room G N (M:derives G (conditions N)):derives G (Le (worker_bound N) (syntax_bound N)).
Proof. eapply transitive;[exact (ArithmeticCallBounds.call_field G Scope [Succ (fuel N);worker_bound N] 1)|].
 eapply and_left;eapply and_right;exact (capacities _ _ M). Defined.
Import ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Definition source N w r n t u:=And (conditions N) (And (reserve N w) (And (Le r w) (And (Le n w)
 (And (Le t w) (And (Le u w) (And (seen true N (Succ n) t) (seen false N n u))))))).
Lemma source_rename N w r n t u f : rename_formula f (source N w r n t u)=
 source (rename_parameters f N) (rename_term f w) (rename_term f r) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. unfold source,seen;cbn [rename_formula];rewrite conditions_rename,reserve_rename,!fact_rename;reflexivity. Qed.

Definition produced N w r n t u:=BEx (ArithmeticWorkerBodyRankOneResult.code w) (And
 (observed (rename_parameters S N) (shift_term r) (shift_term n) (shift_term t) (shift_term u) (Var 0))
 (seen true (rename_parameters S N) (shift_term n) (Var 0))).
Lemma produced_rename N w r n t u f:rename_formula f (produced N w r n t u)=
 produced (rename_parameters f N) (rename_term f w) (rename_term f r) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. unfold produced,BEx,observed,seen;cbn [rename_formula rename_term];rewrite !rename_shift,ArithmeticWorkerBodyRankOneResult.code_rename,
 ArithmeticHereditaryFacts.fact_rename,fact_rename;cbn [map rename_term lift_rename];
 unfold rename_parameters;cbn;rewrite !rename_shift;reflexivity. Qed.
Definition produce G N w r n t u x (B:derives G (Le x (ArithmeticWorkerBodyRankOneResult.code w)))
 (R:derives G (observed N r n t u x)) (X:derives G (seen true N n x)):derives G (produced N w r n t u).
Proof. apply (ex_intro _ _ x);unfold inst,observed,seen,ArithmeticHereditaryFacts.fact;cbn [subst_formula subst_term replace_zero].
 rewrite !fact_subst,!instantiate_shift_term;cbn [map subst_term replace_zero rename_parameters map_parameters worker_table worker_bound normal_table normal_bound].
 unfold shift_term;fold shift_term;rewrite !instantiate_shift_term;apply and_intro;[exact B|apply and_intro;[exact R|exact X]]. Defined.
Definition image_scopes_source G N w r n t u (H:derives G (source N w r n t u)):
 derives G (And (scope N (Succ n) t) (scope N n u)).
Proof.
 assert (M:derives G (conditions N)) by (select H).
 assert (RES:derives G (reserve N w)) by (select H). unfold reserve in RES.
 assert (SW:derives G (Le (Succ w) (worker_bound N))).
 { eapply transitive with (t:=raw_limit w);[apply ArithmeticDigitBounds.extend_left|eapply transitive;[apply raw_cover|select RES]]. }
 assert (sN:derives G (Le (Succ n) (worker_bound N))) by (eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;select H|exact SW]).
 assert (TW:derives G (Le t (worker_bound N))) by (eapply transitive;[select H|apply ArithmeticCallBounds.forget_successor;exact SW]).
 assert (UW:derives G (Le u (worker_bound N))) by (eapply transitive;[select H|apply ArithmeticCallBounds.forget_successor;exact SW]).
 apply and_intro.
 - eapply ArithmeticWorkerBodyRankOneOrigin.scoped;[exact M|exact sN|exact TW|select H].
 - eapply ArithmeticWorkerBodyRankOneOrigin.scoped;[exact M|apply ArithmeticCallBounds.forget_successor;exact sN|exact UW|eapply (ArithmeticWorkerBodyAtomicFields.promote _ true N);[exact M|select H]].
Defined.
Definition original_value_source G N w r n t u I x C T U (H:derives G (source N w r n t u))
 (MC:derives G (model (original_limit w) C (Succ (original_limit w))))
 (MT:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (raw_limit w) T))
 (MU:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (worker_bound N) U))
 (HI:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.Identity [n;I]))
 (PUSH:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.Push [Zero;n;u;binary GExtend I u]))
 (FX:derives G (ArithmeticFusedZeroReplaySyntax.raw (raw_limit w) T n (binary GExtend I u) t x))
 (SX:derives G (scope N n x)) : derives G (produced N w r n t u).
Proof.
 assert (M:derives G (conditions N)) by (select H).
 assert (RES:derives G (reserve N w)) by (select H). unfold reserve in RES.
 assert (Croom:derives G (Le (original_limit w) (worker_bound N))) by (select RES).
 assert (Rroom:derives G (Le (ArithmeticJointApplicationBounds.limit (raw_limit w)) (worker_bound N))) by (select RES).
 assert (frames:derives G (ArithmeticFusedZeroReplaySyntax.models N (raw_limit w) T U)) by
 (apply and_intro;[exact M|apply and_intro;[exact MT|apply and_intro;assumption]]).
 pose proof (image_scopes_source _ _ _ _ _ _ _ H) as scopes.
 pose proof (ArithmeticRawSingleSubstitution.single G (syntax_bound N) (syntax_table N) (worker_bound N) U (worker_table N) w n I u t x
 (original_model _ _ M) MU (worker_model _ _ M) HI (transitive _ _ _ _ Croom (syntax_room _ _ M))
 (and_left _ _ _ scopes) (and_right _ _ _ scopes) (ArithmeticFusedZeroReplaySyntax.export _ _ _ _ _ _ _ frames FX)
 ltac:(select H) ltac:(select H) ltac:(select H)) as original_sub.
 pose proof (ArithmeticSubstitutionModelRecovery.recover _ _ _ _ _ w n Zero u t x (original_model _ _ M) MC (reflexive _ _)
 (zero _ _) (and_left _ _ _ scopes) (and_right _ _ _ scopes) original_sub ltac:(select H) ltac:(select H) ltac:(select H)) as compact.
 assert (sW:derives G (Le (Succ w) (raw_limit w))) by apply ArithmeticDigitBounds.extend_left.
 assert (wW:derives G (Le w (worker_bound N))) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact sW|eapply transitive;[apply raw_cover|exact Rroom]]).
 assert (normal_x:derives G (seen true N n x)).
 { eapply (ArithmeticWorkerBodyAtomicSubstitution.preserved _ true N (original_limit w) C t n Zero u);[|exact compact|select H|select H|exact SX|].
   - apply and_intro;[exact M|apply and_intro;assumption].
   - apply ArithmeticAdditionOrder.monotone;eapply transitive;[select H|exact wW|select H|exact wW]. }
 assert (BX:derives G (Le x (raw_limit w))) by (apply ArithmeticDiscreteOrder.reflects;exact (field_bound G T (Succ (raw_limit w)) Scope [n;binary GExtend I u;t;x] 3 FX)).
 assert (all_r:forall j,derives G (Le j (Succ w))->derives G (observed N j n t u x)).
 { intros j bound.
   pose proof (ArithmeticFusedZeroReplay.Ranked.with_table j G N (raw_limit w) T U t n (binary GExtend I u) x
    (transitive _ _ _ _ bound sW) frames FX normal_x) as HR.
   eapply ArithmeticHereditaryConstructors.substitute;[exact (worker_model _ _ M)|exact PUSH| |].
   - eapply ArithmeticFactTransport.transport;[|exact HR].
     split;[apply eq_reflexivity|split;[apply symmetry,ArithmeticAdditionOrder.left_zero|repeat (split;[apply eq_reflexivity|]);exact tt]].
   - eapply transitive with (t:=result_limit w);[|select RES].
     unfold result_limit,ArithmeticHereditaryProgram.query,invoke.
     assert (BN:derives G (Le n w)) by (select H);assert (BT:derives G (Le t w)) by (select H);assert (BU:derives G (Le u w)) by (select H);pair_bounds. }
 pose proof (all_r r (successor_right _ _ _ ltac:(select H))) as HR.
 eapply (produce G N w r n t u x);[|exact HR|exact normal_x].
 eapply (ArithmeticWorkerBodyRankOneOrigin.normal_input _ N n t u x);[exact M| |apply all_r;apply ArithmeticSuccessorDeductions.successor_monotone,zero].
 apply and_intro;[eapply and_left;exact scopes|apply and_intro;[eapply (ArithmeticWorkerBodyAtomicFields.promote _ true N);[exact M|select H]|]].
 apply and_intro;[select H|apply and_intro;select H].
Defined.
Local Ltac lift_fact p name :=
 pose proof (renaming _ _ S p) as name;
 repeat first [rewrite source_rename in name|rewrite inputs_rename in name|rewrite ArithmeticCheckerFacts.model_rename in name
 |rewrite ArithmeticRawReplacementProgram.model_rename in name|rewrite ArithmeticHereditaryFacts.model_rename in name
 |rewrite ArithmeticHereditaryFacts.fact_rename in name|rewrite ArithmeticRawReplacementProgram.fact_rename in name
 |rewrite id_rename in name|rewrite raw_rename in name|rewrite orig_rename in name
 |rewrite ArithmeticBinaryConstructors.binary_rename in name];
 cbn [map rename_term] in name;
 repeat first [rewrite ArithmeticBinaryConstructors.binary_rename in name|rewrite raw_rename in name|rewrite orig_rename in name|rewrite id_rename in name].
Definition shifted_raw G w T n I u t
 (X:derives G (ArithmeticFusedZeroReplaySyntax.raw (shift_term (raw_limit w)) (shift_term T) (shift_term n)
      (shift_term (binary GExtend I u)) (shift_term t) (Var 0))):
 derives G (ArithmeticFusedZeroReplaySyntax.raw (raw_limit (shift_term w)) (shift_term T) (shift_term n)
      (binary GExtend (shift_term I) (shift_term u)) (shift_term t) (Var 0)).
Proof. unfold shift_term in X;rewrite raw_rename,ArithmeticBinaryConstructors.binary_rename in X;exact X. Defined.
Definition with_identity_source G N w r n t u I C T U (H:derives G (source N w r n t u))
 (MC:derives G (model (original_limit w) C (Succ (original_limit w))))
 (MT:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (raw_limit w) T))
 (MU:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (worker_bound N) U))
 (BI:derives G (Le I (identity_limit w)))
 (HI:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.Identity [n;I]))
 (SI:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.EnvScope [n;n;I])):
 derives G (produced N w r n t u).
Proof.
 assert (M:derives G (conditions N)) by (select H).
 assert (RES:derives G (reserve N w)) by (select H). unfold reserve in RES.
 assert (bn:derives G (Le n w)) by (select H).
 assert (bt:derives G (Le t w)) by (select H).
 assert (bu:derives G (Le u w)) by (select H).
 assert (bw:derives G (Le (Succ w) (input_limit w))) by apply ArithmeticAdditionCancellation.extend_right.
 assert (be:derives G (Le (binary GExtend I u) (input_limit w))) by
 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left];unfold binary;pair_bounds).
 assert (bs:derives G (Le (Succ n) (Succ w))) by (apply ArithmeticSuccessorDeductions.successor_monotone;exact bn).
 pose proof (image_scopes_source _ _ _ _ _ _ _ H) as scopes.
 assert (PUSH:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N))
              ArithmeticHereditaryProgram.Push [Zero;n;u;binary GExtend I u])).
 { eapply ArithmeticHereditaryConstructors.push_zero;[exact (worker_model _ _ M)|exact HI|].
   eapply transitive with (t:=push_limit w);[unfold push_limit,ArithmeticHereditaryProgram.query,invoke;pair_bounds|select RES]. }
 assert (ENV:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N))
              ArithmeticHereditaryProgram.EnvScope [n;Succ n;binary GExtend I u])).
 { eapply ArithmeticHereditaryConstructors.scope_extension;[exact (worker_model _ _ M)|exact SI|eapply and_right;exact scopes|].
   eapply transitive with (t:=scope_limit w);[unfold scope_limit,ArithmeticHereditaryProgram.query,invoke;pair_bounds|select RES]. }
 assert (small:derives G (Le (ArithmeticUniformRawReplacement.size (input_limit w)) (raw_limit w))) by apply ArithmeticAdditionCancellation.extend_right.
 assert (large:derives G (Le (raw_limit w) (syntax_bound N))) by (eapply transitive;[apply raw_cover|];eapply transitive;[select RES|exact (syntax_room _ _ M)]).
 assert (IN:derives G (ArithmeticUniformRawReplacement.inputs (syntax_bound N) (syntax_table N) (worker_bound N) (worker_table N)
    (input_limit w) n (Succ n) (binary GExtend I u) t)).
 { apply and_intro;[exact (original_model _ _ M)|apply and_intro;[exact (worker_model _ _ M)|]].
   apply and_intro;[exact ENV|apply and_intro;[eapply and_left;exact scopes|]].
   apply and_intro;[eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact bs|exact bw]|].
   apply and_intro;[eapply transitive;[exact bs|exact bw]|]. apply and_intro;[exact be|].
   eapply transitive;[apply successor_right;exact bt|exact bw]. }
 pose proof (ArithmeticUniformRawTransfer.total _ _ _ _ _ _ _ _ _ T _ _ _ _ IN (original_model _ _ M) MT
      (transitive _ _ _ _ small large) small) as exists_x.
 unfold ArithmeticFusedZeroReplaySyntax.raw_model in MT,MU.
 lift_fact H PH. lift_fact MC PC. lift_fact MT PT. lift_fact MU PU. lift_fact HI PI. lift_fact PUSH PP.
 eapply ex_elim;[exact exists_x|];unfold shift_formula;rewrite produced_rename.
 eapply (original_value_source _ (rename_parameters S N) (shift_term w) (shift_term r) (shift_term n) (shift_term t) (shift_term u)
       (shift_term I) (Var 0) (shift_term C) (shift_term T) (shift_term U));
       [relax PH|relax PC|relax PT|relax PU|relax PI|relax PP| |].
 - match goal with |-derives (?F::?C) _=>exact (shifted_raw _ w T n I u t (and_left _ _ _ (and_right _ _ _ (here C F)))) end.
 - match goal with |-derives (?F::?C) _=>exact (and_right _ _ _ (and_right _ _ _ (here C F))) end.
Defined.

Definition widen_identity G N w L op args (M:derives G (conditions N)) (res:derives G (reserve N w))
 (ML:derives G (ArithmeticHereditaryFacts.model (identity_limit w) (syntax_table N) (Succ (syntax_bound N)) L (Succ (identity_limit w))))
 (X:derives G (ArithmeticHereditaryFacts.fact L (Succ (identity_limit w)) op args)):
 derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) op args).
Proof. eapply ArithmeticHereditaryCarrier.two_model_fact;[eapply and_left;exact res|apply reflexive|exact (original_model _ _ M)
 |exact (original_model _ _ M)|exact ML|exact (worker_model _ _ M)|exact X]. Defined.
Definition shifted_id G w L op args
 (X:derives G (ArithmeticHereditaryFacts.fact (shift_term L) (Succ (shift_term (identity_limit w))) op args)):
 derives G (ArithmeticHereditaryFacts.fact (shift_term L) (Succ (identity_limit (shift_term w))) op args).
Proof. unfold shift_term in X;rewrite id_rename in X;exact X. Defined.
Definition shifted_id_bound G w I (X:derives G (Le I (shift_term (identity_limit w)))):
 derives G (Le I (identity_limit (shift_term w))).
Proof. unfold shift_term in X;rewrite id_rename in X;exact X. Defined.
Definition with_tables_source G N w r n t u C T U L (H:derives G (source N w r n t u))
 (MC:derives G (model (original_limit w) C (Succ (original_limit w))))
 (MT:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (raw_limit w) T))
 (MU:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (worker_bound N) U))
 (ML:derives G (ArithmeticHereditaryFacts.model (identity_limit w) (syntax_table N) (Succ (syntax_bound N)) L (Succ (identity_limit w)))):
 derives G (produced N w r n t u).
Proof.
 assert (M:derives G (conditions N)) by (select H).
 assert (RES:derives G (reserve N w)) by (select H).
 assert (ID:derives G (Le (identity_limit w) (worker_bound N))) by (eapply and_left;exact RES).
 pose proof (ArithmeticElementaryIdentityExport.identity_at G w (syntax_bound N) (identity_limit w) (syntax_table N) L n
  (original_model _ _ M) ML (transitive _ _ _ _ ID (syntax_room _ _ M)) (reflexive _ _) ltac:(select H)) as EX.
 unfold ArithmeticFusedZeroReplaySyntax.raw_model in MT,MU.
 lift_fact H PH. lift_fact MC PC. lift_fact MT PT. lift_fact MU PU. lift_fact ML PL.
 pose proof (renaming _ _ S M) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S RES) as PR;rewrite reserve_rename in PR.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite produced_rename.
 eapply (with_identity_source _ (rename_parameters S N) (shift_term w) (shift_term r) (shift_term n) (shift_term t)
       (shift_term u) (Var 0) (shift_term C) (shift_term T) (shift_term U));
       [relax PH|relax PC|relax PT|relax PU| | |].
 - match goal with |-derives (?F::?C) _=>exact (shifted_id_bound _ w _ (and_left _ _ _ (here C F))) end.
 - eapply (widen_identity _ (rename_parameters S N) (shift_term w) (shift_term L));[relax PM|relax PR|relax PL|].
   match goal with |-derives (?F::?C) _=>exact (shifted_id _ w L ArithmeticHereditaryProgram.Identity _ (and_left _ _ _ (and_right _ _ _ (here C F)))) end.
 - eapply (widen_identity _ (rename_parameters S N) (shift_term w) (shift_term L));[relax PM|relax PR|relax PL|].
   match goal with |-derives (?F::?C) _=>exact (shifted_id _ w L ArithmeticHereditaryProgram.EnvScope _ (and_right _ _ _ (and_right _ _ _ (here C F)))) end.
Defined.

Definition shifted_original G w C (X:derives G (model (shift_term (original_limit w)) C (Succ (shift_term (original_limit w))))):
 derives G (model (original_limit (shift_term w)) C (Succ (original_limit (shift_term w)))).
Proof. unfold shift_term in X;rewrite orig_rename in X;exact X. Defined.
Definition shifted_small G N w T (X:derives G (ArithmeticFusedZeroReplaySyntax.raw_model (rename_parameters S N) (shift_term (raw_limit w)) T)):
 derives G (ArithmeticFusedZeroReplaySyntax.raw_model (rename_parameters S N) (raw_limit (shift_term w)) T).
Proof. unfold shift_term in X;rewrite raw_rename in X;exact X. Defined.
Definition shifted_id_model G N w L (X:derives G (ArithmeticHereditaryFacts.model (shift_term (identity_limit w))
 (shift_term (syntax_table N)) (Succ (shift_term (syntax_bound N))) L (Succ (shift_term (identity_limit w))))):
 derives G (ArithmeticHereditaryFacts.model (identity_limit (shift_term w)) (shift_term (syntax_table N))
 (Succ (shift_term (syntax_bound N))) L (Succ (identity_limit (shift_term w)))).
Proof. unfold shift_term in X;rewrite id_rename in X;exact X. Defined.
Definition with_full_source G N w r n t u C T U (H:derives G (source N w r n t u))
 (MC:derives G (model (original_limit w) C (Succ (original_limit w))))
 (MT:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (raw_limit w) T))
 (MU:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (worker_bound N) U))
 :derives G (produced N w r n t u).
Proof.
 unfold ArithmeticFusedZeroReplaySyntax.raw_model in MT,MU.
 lift_fact H PH. lift_fact MC PC. lift_fact MT PT. lift_fact MU PU.
 eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G (identity_limit w) (syntax_table N) (Succ (syntax_bound N)) (Succ (identity_limit w)))|];unfold shift_formula;rewrite produced_rename.
 eapply (with_tables_source _ (rename_parameters S N) (shift_term w) (shift_term r) (shift_term n) (shift_term t) (shift_term u) (shift_term C) (shift_term T) (shift_term U) (Var 0));
 [relax PH|relax PC|relax PT|relax PU|].
 match goal with |-derives (?F::?Ctx) _=>exact (shifted_id_model _ N w (Var 0) (and_right _ _ _ (here Ctx F))) end.
Defined.
Definition with_small_source G N w r n t u C T (H:derives G (source N w r n t u))
 (MC:derives G (model (original_limit w) C (Succ (original_limit w))))
 (MT:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (raw_limit w) T))
 :derives G (produced N w r n t u).
Proof.
 unfold ArithmeticFusedZeroReplaySyntax.raw_model in MT.
 lift_fact H PH. lift_fact MC PC. lift_fact MT PT.
 eapply ex_elim;[exact (ArithmeticRawReplacementProgram.exists_model G (worker_bound N) (syntax_table N) (Succ (syntax_bound N)) (Succ (worker_bound N)))|];unfold shift_formula;rewrite produced_rename.
 eapply (with_full_source _ (rename_parameters S N) (shift_term w) (shift_term r) (shift_term n) (shift_term t) (shift_term u) (shift_term C) (shift_term T) (Var 0));
 [relax PH|relax PC|relax PT|].
 match goal with |-derives (?F::?Ctx) _=>exact (and_right _ _ _ (here Ctx F)) end.
Defined.
Definition with_original_source G N w r n t u C (H:derives G (source N w r n t u))
 (MC:derives G (model (original_limit w) C (Succ (original_limit w))))
 :derives G (produced N w r n t u).
Proof.
 lift_fact H PH. lift_fact MC PC.
 eapply ex_elim;[exact (ArithmeticRawReplacementProgram.exists_model G (raw_limit w) (syntax_table N) (Succ (syntax_bound N)) (Succ (raw_limit w)))|];unfold shift_formula;rewrite produced_rename.
 eapply (with_small_source _ (rename_parameters S N) (shift_term w) (shift_term r) (shift_term n) (shift_term t) (shift_term u) (shift_term C) (Var 0));
 [relax PH|relax PC|].
 match goal with |-derives (?F::?Ctx) _=>exact (shifted_small _ N w (Var 0) (and_right _ _ _ (here Ctx F))) end.
Defined.
Definition total G N w r n t u  (H:derives G (source N w r n t u))
 :derives G (produced N w r n t u).
Proof.
 lift_fact H PH. 
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (original_limit w) (Succ (original_limit w)))|];unfold shift_formula;rewrite produced_rename.
 eapply (with_original_source _ (rename_parameters S N) (shift_term w) (shift_term r) (shift_term n) (shift_term t) (shift_term u) (Var 0));
 [relax PH|].
 match goal with |-derives (?F::?Ctx) _=>exact (shifted_original _ w (Var 0) (and_right _ _ _ (here Ctx F))) end.
Defined.

Definition observed_bound G N w r n t u v (M:derives G (conditions N))
 (F:derives G (observed N r n t u v)) (E:derives G (produced N w r n t u)):
 derives G (Le v (ArithmeticWorkerBodyRankOneResult.code w)).
Proof. pose proof (renaming _ _ S F) as PF;rewrite observed_rename in PF.
 pose proof (renaming _ _ S M) as PM;rewrite conditions_rename in PM.
 eapply ex_elim;[exact E|];unfold shift_formula;cbn [rename_formula];rewrite ArithmeticWorkerBodyRankOneResult.code_rename.
 match goal with |-derives (?Z::?C) _=>pose proof (and_left _ _ _ (here C Z)) as B;
 pose proof (and_left _ _ _ (and_right _ _ _ (here C Z))) as R end.
 eapply left_equality;[eapply (ArithmeticHereditaryFunctionality.substitute_unique _ (ArithmeticWorkerBodySiblingOrigin.frame (rename_parameters S N))
 (shift_term r) Zero (shift_term n) (shift_term t) (shift_term u) (Var 0) (shift_term v));
 [eapply ArithmeticWorkerBodySiblingOrigin.functional;relax PM|exact R|relax PF]|].
 unfold shift_term at 2;rewrite <- ArithmeticWorkerBodyRankOneResult.code_rename;exact B.
Defined.
Definition from_source G N w r n t u v (S:derives G (source N w r n t u)) (F:derives G (observed N r n t u v)):
 derives G (Le v (ArithmeticWorkerBodyRankOneResult.code w)).
Proof. eapply observed_bound;[select S|exact F|exact (total G N w r n t u S)]. Defined.
Definition incoming G N w r n t u v (H:derives G (inputs N w r n t u v)):derives G (source N w r n t u).
Proof. unfold source,inputs in *;repeat first [select H|apply and_intro]. Defined.
Definition bound G N w r n t u v (H:derives G (inputs N w r n t u v)):derives G (Le v (ArithmeticWorkerBodyRankOneResult.code w)).
Proof. eapply from_source;[exact (incoming _ _ _ _ _ _ _ _ H)|select H]. Defined.
Definition image_scopes G N w r n t u v (H:derives G (inputs N w r n t u v)):
 derives G (And (scope N (Succ n) t) (scope N n u)).
Proof. exact (image_scopes_source _ _ _ _ _ _ _ (incoming _ _ _ _ _ _ _ _ H)). Defined.
Definition original_value G N w r n t u v I x C T U (H:derives G (inputs N w r n t u v))
 (MC:derives G (model (original_limit w) C (Succ (original_limit w))))
 (MT:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (raw_limit w) T))
 (MU:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (worker_bound N) U))
 (HI:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.Identity [n;I]))
 (PUSH:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.Push [Zero;n;u;binary GExtend I u]))
 (FX:derives G (ArithmeticFusedZeroReplaySyntax.raw (raw_limit w) T n (binary GExtend I u) t x))
 (SX:derives G (scope N n x)) : derives G (Le v (ArithmeticWorkerBodyRankOneResult.code w)).
Proof. exact (bound _ _ _ _ _ _ _ _ H). Defined.
Definition with_identity G N w r n t u v I C T U (H:derives G (inputs N w r n t u v))
 (MC:derives G (model (original_limit w) C (Succ (original_limit w))))
 (MT:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (raw_limit w) T))
 (MU:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (worker_bound N) U))
 (BI:derives G (Le I (identity_limit w)))
 (HI:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.Identity [n;I]))
 (SI:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.EnvScope [n;n;I])):
 derives G (Le v (ArithmeticWorkerBodyRankOneResult.code w)).
Proof. exact (bound _ _ _ _ _ _ _ _ H). Defined.
Definition with_tables G N w r n t u v C T U L (H:derives G (inputs N w r n t u v))
 (MC:derives G (model (original_limit w) C (Succ (original_limit w))))
 (MT:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (raw_limit w) T))
 (MU:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (worker_bound N) U))
 (ML:derives G (ArithmeticHereditaryFacts.model (identity_limit w) (syntax_table N) (Succ (syntax_bound N)) L (Succ (identity_limit w)))):
 derives G (Le v (ArithmeticWorkerBodyRankOneResult.code w)).
Proof. exact (bound _ _ _ _ _ _ _ _ H). Defined.
Definition with_full G N w r n t u v C T U (H:derives G (inputs N w r n t u v))
 (MC:derives G (model (original_limit w) C (Succ (original_limit w))))
 (MT:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (raw_limit w) T))
 (MU:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (worker_bound N) U))
 :derives G (Le v (ArithmeticWorkerBodyRankOneResult.code w)).
Proof. exact (bound _ _ _ _ _ _ _ _ H). Defined.
Definition with_small G N w r n t u v C T (H:derives G (inputs N w r n t u v))
 (MC:derives G (model (original_limit w) C (Succ (original_limit w))))
 (MT:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (raw_limit w) T))
 :derives G (Le v (ArithmeticWorkerBodyRankOneResult.code w)).
Proof. exact (bound _ _ _ _ _ _ _ _ H). Defined.
Definition with_original G N w r n t u v C (H:derives G (inputs N w r n t u v))
 (MC:derives G (model (original_limit w) C (Succ (original_limit w))))
 :derives G (Le v (ArithmeticWorkerBodyRankOneResult.code w)).
Proof. exact (bound _ _ _ _ _ _ _ _ H). Defined.
Definition generated G N n D Ann t C u F A w B r
 (M:derives G (conditions N)) (reserve_room:derives G (reserve N w))
 (R:derives G (Le r w)) (depth:derives G (Le n w)) (body:derives G (Le t w)) (classifier:derives G (Le C w)) (argument:derives G (Le u w))
 (subject_normal:derives G (seen true N (Succ n) t)) (classifier_normal:derives G (seen true N (Succ n) C)) (atomic:derives G (seen false N n u))
 (packet:derives G (ArithmeticFusedWorkerStep.completed N B r n D Ann t C u))
 (app:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.Apply
  [Succ r;n;binary TLam Ann t;u;F])) (type:derives G (typing N n D F A)) :
 derives G (And (Le F (ArithmeticWorkerBodyRankOneResult.code w)) (Le A (ArithmeticWorkerBodyRankOneResult.code w))).
Proof.
 assert (BD:derives G (source N w r n t u)) by (unfold source;apply and_intro;[exact M|];apply and_intro;[exact reserve_room|];repeat first [assumption|apply and_intro]).
 assert (CD:derives G (source N w r n C u)) by (unfold source;apply and_intro;[exact M|];apply and_intro;[exact reserve_room|];repeat first [assumption|apply and_intro]).
 pose proof (push 2 B G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 B G _ BD) as PB;unfold raise in PB;rewrite source_rename in PB.
 pose proof (push 2 B G _ CD) as PC;unfold raise in PC;rewrite source_rename in PC.
 pose proof (push 2 B G _ app) as PA;unfold raise in PA;rewrite ArithmeticHereditaryFacts.fact_rename in PA;cbn [map rename_term] in PA;
 rewrite ArithmeticBinaryConstructors.binary_rename in PA.
 pose proof (push 2 B G _ type) as PY;unfold raise in PY;rewrite typing_rename in PY.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2 B);[|exact packet].
 unfold raise;cbn [rename_formula];rewrite ArithmeticWorkerBodyRankOneResult.code_rename.
 match goal with |-derives (?K::?Ctx) _=>
  pose proof (ArithmeticWorkerBodyRankOneOrigin.observed _ (up_parameters 2 N) (up 2 r) (up 2 n) (up 2 D) (up 2 Ann) (up 2 t)
    (up 2 C) (up 2 u) (Var 1) (Var 0) (up 2 F) (up 2 A) (under _ _ _ PM) (here Ctx K) (under _ _ _ PA) (under _ _ _ PY)) as matched end.
 apply and_intro.
 - eapply left_equality;[eapply and_left;exact matched|]. eapply from_source;[relax PB|eapply and_left;apply here].
 - eapply left_equality;[eapply and_right;exact matched|]. eapply from_source;[relax PC|eapply and_left;eapply and_right;apply here].
Defined.

End ArithmeticWorkerBodyAtomicResult.
Print Assumptions ArithmeticWorkerBodyAtomicResult.bound.
Print Assumptions ArithmeticWorkerBodyAtomicResult.generated.
Print Assumptions ArithmeticWorkerBodyAtomicResult.total.
