(** Replay an actual weakened source field in a single extended identity environment. The substituted argument may itself be a lambda. *)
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
 ArithmeticBoundedQuantifierBlocks ArithmeticFusedWorkerStep ArithmeticDigitSubstitution ArithmeticFactTransport ArithmeticFiniteSetActions ArithmeticScopeModelRecovery ArithmeticWorkerBodyAtomicResult ArithmeticShiftCancellation.

Module ArithmeticWorkerBodyWeakField.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticWorkerBodyAtomicSyntax.ArithmeticWorkerBodyAtomicSyntax.

Import ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyAtomicResult.ArithmeticWorkerBodyAtomicResult.
Local Ltac select p:=ArithmeticWorkerBodyRankOneResult.select_from p.
Local Ltac pair_bounds:=first [assumption|apply reflexive|apply zero|apply ArithmeticStructuralCallBounds.pair_monotone;[pair_bounds|pair_bounds]].
Definition identity N n I:=ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.Identity [n;I].
Definition envscope N n I:=ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.EnvScope [n;n;I].
Definition scoped N n x:=fact (syntax_table N) (Succ (syntax_bound N)) Scope [n;x].
Definition shift N a t:=fact (syntax_table N) (Succ (syntax_bound N)) Shift [Zero;a;t].
Definition data N w r n t u a I:=And (conditions N) (And (reserve N w) (And (Le r w) (And (Le n w)
 (And (Le t w) (And (Le u w) (And (scoped N (Succ n) t) (And (scoped N n u) (And (shift N a t)
 (And (seen true N n a) (And (Le I (identity_limit w)) (And (identity N n I) (envscope N n I)))))))))))).
Lemma data_rename N w r n t u a I f:rename_formula f (data N w r n t u a I)=
 data (rename_parameters f N) (rename_term f w) (rename_term f r) (rename_term f n) (rename_term f t) (rename_term f u)
 (rename_term f a) (rename_term f I).
Proof. unfold data,scoped,shift,seen,identity,envscope;cbn [rename_formula];rewrite conditions_rename,reserve_rename,!fact_rename,id_rename,!ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Definition raw_value G N w r n t u a I T U x (H:derives G (data N w r n t u a I))
 (MT:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (raw_limit w) T))
 (MU:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (worker_bound N) U))
 (FX:derives G (ArithmeticFusedZeroReplaySyntax.raw (raw_limit w) T n (binary GExtend I u) t x)):
 derives G (replaced N r n (binary GExtend I u) t a).
Proof.
 assert (M:derives G (conditions N)) by (select H).
 assert (RES:derives G (reserve N w)) by (select H). unfold reserve in RES.
 assert (Croom:derives G (Le (original_limit w) (worker_bound N))) by (select RES).
 assert (Rroom:derives G (Le (ArithmeticJointApplicationBounds.limit (raw_limit w)) (worker_bound N))) by (select RES).
 assert (frames:derives G (ArithmeticFusedZeroReplaySyntax.models N (raw_limit w) T U)) by
 (apply and_intro;[exact M|apply and_intro;[exact MT|apply and_intro;assumption]]).
 pose proof (ArithmeticRawSingleSubstitution.single G (syntax_bound N) (syntax_table N) (worker_bound N) U (worker_table N) w n I u t x
 (original_model _ _ M) MU (worker_model _ _ M) ltac:(select H) (transitive _ _ _ _ Croom (syntax_room _ _ M))
 ltac:(select H) ltac:(select H) (ArithmeticFusedZeroReplaySyntax.export _ _ _ _ _ _ _ frames FX) ltac:(select H) ltac:(select H) ltac:(select H)) as S.
 pose proof (ArithmeticShiftCancellation.cancel _ _ _ Zero u a t x (original_model _ _ M) ltac:(select H) S) as Ex.
 assert (RR:derives G (ArithmeticFusedZeroReplaySyntax.raw (raw_limit w) T n (binary GExtend I u) t a)).
 { eapply ArithmeticFactTransport.transport;[|exact FX]. do 3 (split;[apply eq_reflexivity|]);split;[exact Ex|exact tt]. }
 eapply (ArithmeticFusedZeroReplay.Ranked.with_table r G N (raw_limit w) T U t n (binary GExtend I u) a);[|exact frames|exact RR|select H].
 eapply transitive;[apply successor_right;select H|apply ArithmeticDigitBounds.extend_left].
Defined.

Definition tables G N w r n t u a I T U (H:derives G (data N w r n t u a I))
 (MT:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (raw_limit w) T))
 (MU:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (worker_bound N) U)):
 derives G (replaced N r n (binary GExtend I u) t a).
Proof.
 assert (M:derives G (conditions N)) by (select H).
 assert (RES:derives G (reserve N w)) by (select H). unfold reserve in RES.
 assert (BI:derives G (Le I (identity_limit w))) by (select H).
 assert (bn:derives G (Le n w)) by (select H).
 assert (bt:derives G (Le t w)) by (select H).
 assert (bu:derives G (Le u w)) by (select H).
 assert (bw:derives G (Le (Succ w) (input_limit w))) by apply ArithmeticAdditionCancellation.extend_right.
 assert (be:derives G (Le (binary GExtend I u) (input_limit w))) by
 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left];unfold binary;pair_bounds).
 assert (bs:derives G (Le (Succ n) (Succ w))) by (apply ArithmeticSuccessorDeductions.successor_monotone;exact bn).

 assert (ENV:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N))
              ArithmeticHereditaryProgram.EnvScope [n;Succ n;binary GExtend I u])).
 { eapply ArithmeticHereditaryConstructors.scope_extension;[exact (worker_model _ _ M)|select H|select H|].
   eapply transitive with (t:=scope_limit w);[unfold scope_limit,ArithmeticHereditaryProgram.query,invoke;pair_bounds|select RES]. }
 assert (small:derives G (Le (ArithmeticUniformRawReplacement.size (input_limit w)) (raw_limit w))) by apply ArithmeticAdditionCancellation.extend_right.
 assert (large:derives G (Le (raw_limit w) (syntax_bound N))) by (eapply transitive;[apply raw_cover|];eapply transitive;[select RES|exact (syntax_room _ _ M)]).
 assert (IN:derives G (ArithmeticUniformRawReplacement.inputs (syntax_bound N) (syntax_table N) (worker_bound N) (worker_table N)
    (input_limit w) n (Succ n) (binary GExtend I u) t)).
 { apply and_intro;[exact (original_model _ _ M)|apply and_intro;[exact (worker_model _ _ M)|]].
   apply and_intro;[exact ENV|apply and_intro;[select H|]].
   apply and_intro;[eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact bs|exact bw]|].
   apply and_intro;[eapply transitive;[exact bs|exact bw]|]. apply and_intro;[exact be|].
   eapply transitive;[apply successor_right;exact bt|exact bw]. }

 pose proof (ArithmeticUniformRawTransfer.total _ _ _ _ _ _ _ _ _ T _ _ _ _ IN (original_model _ _ M) MT
      (transitive _ _ _ _ small large) small) as exists_x.
 pose proof (renaming _ _ S H) as PH;rewrite data_rename in PH.
 unfold ArithmeticFusedZeroReplaySyntax.raw_model in MT,MU.
 pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticRawReplacementProgram.model_rename,raw_rename in PT;cbn [rename_term] in PT;rewrite raw_rename in PT.
 pose proof (renaming _ _ S MU) as PU;rewrite ArithmeticRawReplacementProgram.model_rename in PU.
 eapply ex_elim;[exact exists_x|];unfold shift_formula;rewrite replaced_rename,ArithmeticBinaryConstructors.binary_rename.
 eapply (raw_value _ (rename_parameters S N) (shift_term w) (shift_term r) (shift_term n) (shift_term t) (shift_term u)
 (shift_term a) (shift_term I) (shift_term T) (shift_term U) (Var 0));[relax PH|relax PT|relax PU|].
 match goal with |-derives (?F::?C) _=>exact (shifted_raw _ w T n I u t (and_left _ _ _ (and_right _ _ _ (here C F)))) end.
Defined.
Definition with_small G N w r n t u a I T (H:derives G (data N w r n t u a I))
 (MT:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (raw_limit w) T)):
 derives G (replaced N r n (binary GExtend I u) t a).
Proof. pose proof (renaming _ _ S H) as PH;rewrite data_rename in PH.
 unfold ArithmeticFusedZeroReplaySyntax.raw_model in MT. pose proof (renaming _ _ S MT) as PT;
 rewrite ArithmeticRawReplacementProgram.model_rename,raw_rename in PT;cbn [rename_term] in PT;rewrite raw_rename in PT.
 eapply ex_elim;[exact (ArithmeticRawReplacementProgram.exists_model G (worker_bound N) (syntax_table N) (Succ (syntax_bound N)) (Succ (worker_bound N)))|].
 unfold shift_formula;rewrite replaced_rename,ArithmeticBinaryConstructors.binary_rename.
 eapply (tables _ (rename_parameters S N) (shift_term w) (shift_term r) (shift_term n) (shift_term t) (shift_term u) (shift_term a)
 (shift_term I) (shift_term T) (Var 0));[relax PH|relax PT|].
 match goal with |-derives (?F::?C) _=>exact (and_right _ _ _ (here C F)) end.
Defined.
Definition weak G N w r n t u a I (H:derives G (data N w r n t u a I)):
 derives G (replaced N r n (binary GExtend I u) t a).
Proof. pose proof (renaming _ _ S H) as PH;rewrite data_rename in PH.
 eapply ex_elim;[exact (ArithmeticRawReplacementProgram.exists_model G (raw_limit w) (syntax_table N) (Succ (syntax_bound N)) (Succ (raw_limit w)))|].
 unfold shift_formula;rewrite replaced_rename,ArithmeticBinaryConstructors.binary_rename.
 eapply (with_small _ (rename_parameters S N) (shift_term w) (shift_term r) (shift_term n) (shift_term t) (shift_term u) (shift_term a)
 (shift_term I) (Var 0));[relax PH|].
 match goal with |-derives (?F::?C) _=>exact (shifted_small _ N w (Var 0) (and_right _ _ _ (here C F))) end.
Defined.
End ArithmeticWorkerBodyWeakField.
Print Assumptions ArithmeticWorkerBodyWeakField.weak.
