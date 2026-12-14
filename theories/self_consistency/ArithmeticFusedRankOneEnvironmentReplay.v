(** Rebuild lookups and lifted scopes under a single common data reserve.
    A small copy of the original EnvScope suffices for both totality proofs.
    Functionality identifies the recomputed entries with those observed in the
    larger hereditary table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticSuccessorDeductions ArithmeticCallSyntax ArithmeticClauseFormula
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedDestinationCarriers ArithmeticUniformRawReplacement
 ArithmeticPolynomialEnvironmentScopeRecovery ArithmeticEnvironmentLookupTotality ArithmeticEnvironmentLookupShiftConstruction ArithmeticEnvironmentLookupFunctionality
 ArithmeticPolynomialEnvironmentTotality ArithmeticPolynomialEnvironmentBounds ArithmeticPolynomialEnvironmentSyntax ArithmeticEnvironmentShiftFunctionality
 ArithmeticPairSquaring ArithmeticFusedZeroSelection ArithmeticLiftedEnvironmentSyntax ArithmeticSupportedLiftResult ArithmeticBinaryConstructors
 ArithmeticNumericConstructors ArithmeticScopeConstructors ArithmeticStructuralCallBounds ArithmeticFactTransport.
Module ArithmeticFusedRankOneEnvironmentReplay.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition seed:=ArithmeticUniformRawReplacement.data_limit.
Definition field w:=ArithmeticLiftedEnvironmentSyntax.lifted (ArithmeticPairSquaring.square w).
Definition cost w:=let b:=seed w in ArithmeticFusedZeroSelection.sum
 [ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit b;ArithmeticEnvironmentLookupShiftConstruction.limit b;
 ArithmeticPolynomialEnvironmentBounds.original b;ArithmeticPolynomialEnvironmentBounds.worker b;
 invoke Natural [Zero;Zero];invoke Scope [Succ w;unary TVar (nc 0)];query EnvScope [Succ w;Succ w;field w]].
Definition table N w X:=ArithmeticHereditaryFacts.model (seed w) (syntax_table N) (Succ (syntax_bound N)) X (Succ (seed w)).
Definition models S N w X:=And (conditions S) (And (conditions N) (And (Le (syntax_bound N) (syntax_bound S))
 (And (Le (worker_bound N) (worker_bound S)) (And (Le (cost w) (syntax_bound N)) (And (Le (cost w) (worker_bound N)) (table N w X)))))).
Definition inputs S w n k E:=And (scoped S n k E) (And (Le n w) (And (Le k w) (Le E w))).
Definition getf N E i u:=ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) EnvGet [E;i;u].
Definition lifted N n k E F:=And (ArithmeticSupportedLiftResult.shifted N E F) (scoped N (Succ n) (Succ k) (ArithmeticLiftedEnvironmentSyntax.lifted F)).
Lemma field_ren w f:rename_term f (field w)=field (rename_term f w).
Proof. unfold field;rewrite ArithmeticLiftedEnvironmentSyntax.lifted_rename;reflexivity. Qed.
Lemma cost_ren w f:rename_term f (cost w)=cost (rename_term f w).
Proof. unfold cost;cbn [ArithmeticFusedZeroSelection.sum fold_right rename_term];rewrite ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit_rename,
 ArithmeticEnvironmentLookupShiftConstruction.limit_rename,ArithmeticPolynomialEnvironmentBounds.original_rename,ArithmeticPolynomialEnvironmentBounds.worker_rename;
 unfold query;rewrite !ArithmeticCallSyntax.invoke_rename;cbn [map rename_term];rewrite field_ren;reflexivity. Qed.
Lemma table_ren N w X f:rename_formula f (table N w X)=table (rename_parameters f N) (rename_term f w) (rename_term f X).
Proof. unfold table;rewrite ArithmeticHereditaryFacts.model_rename;reflexivity. Qed.
Lemma models_ren S N w X f:rename_formula f (models S N w X)=models (rename_parameters f S) (rename_parameters f N) (rename_term f w) (rename_term f X).
Proof. unfold models;cbn [rename_formula];rewrite !conditions_rename,cost_ren,table_ren;reflexivity. Qed.
Lemma inputs_ren S w n k E f:rename_formula f (inputs S w n k E)=inputs (rename_parameters f S) (rename_term f w) (rename_term f n) (rename_term f k) (rename_term f E).
Proof. unfold inputs;cbn [rename_formula];rewrite scoped_rename;reflexivity. Qed.
Lemma getf_ren N E i u f:rename_formula f (getf N E i u)=getf (rename_parameters f N) (rename_term f E) (rename_term f i) (rename_term f u).
Proof. unfold getf;rewrite ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Lemma lifted_ren N n k E F f:rename_formula f (lifted N n k E F)=lifted (rename_parameters f N) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f F).
Proof. unfold lifted;cbn [rename_formula];rewrite ArithmeticSupportedLiftResult.shifted_rename,scoped_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename;reflexivity. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Local Ltac pay X:=eapply transitive;[|exact X];unfold cost;ArithmeticFusedZeroSelection.pick.
Definition scope G S N w X n k E (M:derives G (models S N w X)) (I:derives G (inputs S w n k E)):
 derives G (ArithmeticHereditaryFacts.fact X (Succ (seed w)) EnvScope [n;k;E]).
Proof.
 assert (MS:derives G (conditions S)) by (get M). assert (MN:derives G (conditions N)) by (get M).
 assert (BS:derives G (Le (cost w) (syntax_bound N))) by (get M).
 eapply (ArithmeticPolynomialEnvironmentScopeRecovery.recover _ _ _ _ _ _ _ (seed w) X E n k);
 [exact (original_model _ _ MS)|exact (worker_model _ _ MS)|exact (original_model _ _ MN)|get M|pay BS|get I|].
 apply ArithmeticUniformRawReplacement.environment_bound;get I.
Defined.
Definition lookup G S N w X n k E i u (M:derives G (models S N w X)) (I:derives G (inputs S w n k E))
 (BI:derives G (Le (Succ i) k)) (V:derives G (getf S E i u)):derives G (getf N E i u).
Proof.
 assert (MN:derives G (conditions N)) by (get M). assert (BW:derives G (Le (cost w) (worker_bound N))) by (get M).
 pose proof (ArithmeticEnvironmentLookupTotality.lookup_total G (seed w) (syntax_table N) (Succ (syntax_bound N)) X (worker_bound N) (worker_table N)
 E n k i ltac:(get M) (worker_model _ _ MN) ltac:(pay BW) (scope _ _ _ _ _ _ _ _ M I) BI) as EX.
 pose proof (renaming _ _ Datatypes.S M) as PM;rewrite models_ren in PM.
 pose proof (renaming _ _ Datatypes.S V) as PV;rewrite getf_ren in PV.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite getf_ren.
 match goal with |-derives ?K _=>
 assert (GL:derives K (getf (rename_parameters Datatypes.S N) (shift_term E) (shift_term i) (Var 0))) by (eapply and_right;apply here);
 assert (GN:derives K (getf (rename_parameters Datatypes.S S) (shift_term E) (shift_term i) (Var 0))) by
 (eapply (ArithmeticTypedDestinationCarriers.worker _ (rename_parameters Datatypes.S N) (rename_parameters Datatypes.S S) EnvGet);[apply under;get PM|apply under;get PM|apply under;get PM|apply under;get PM|exact GL]);
 assert (EQ:derives K (Eq (Var 0) (shift_term u))) by (eapply (ArithmeticEnvironmentLookupFunctionality.lookup_unique _ _ _ _ _ (shift_term E) (shift_term i));
 [eapply worker_model;apply under;get PM|exact GN|apply under;exact PV]) end.
 eapply ArithmeticFactTransport.transport;[|exact GL];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EQ|exact tt]]].
Defined.
Definition finish_lift G S N w X n k E F Y (M:derives G (models S N w X)) (I:derives G (inputs S w n k E))
 (SF:derives G (ArithmeticSupportedLiftResult.shifted S E F)) (BY:derives G (Le Y (ArithmeticPairSquaring.square E)))
 (SY:derives G (ArithmeticSupportedLiftResult.shifted N E Y)) (CY:derives G (scoped N (Succ n) k Y)):derives G (lifted N n k E F).
Proof.
 assert (MS:derives G (conditions S)) by (get M). assert (MN:derives G (conditions N)) by (get M).
 assert (BS:derives G (Le (cost w) (syntax_bound N))) by (get M). assert (BW:derives G (Le (cost w) (worker_bound N))) by (get M).
 pose proof (ArithmeticTypedDestinationCarriers.worker G N S EnvShift [E;Y] MN MS ltac:(get M) ltac:(get M) SY) as SS.
 pose proof (ArithmeticEnvironmentShiftFunctionality.shift_unique G _ _ _ _ E Y F (original_model _ _ MS) (worker_model _ _ MS) SS SF) as EQ.
 assert (SF':derives G (ArithmeticSupportedLiftResult.shifted N E F)) by (eapply ArithmeticFactTransport.transport;[|exact SY];split;[apply eq_reflexivity|split;[exact EQ|exact tt]]).
 assert (CF:derives G (scoped N (Succ n) k F)) by (eapply ArithmeticFactTransport.transport;[|exact CY];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EQ|exact tt]]]).
 assert (NB:derives G (Le (Succ n) (Succ w))) by (apply ArithmeticSuccessorDeductions.successor_monotone;get I).
 assert (KB:derives G (Le (Succ k) (Succ w))) by (apply ArithmeticSuccessorDeductions.successor_monotone;get I).
 assert (BF:derives G (Le F (ArithmeticPairSquaring.square w))) by (eapply left_equality;[exact EQ|eapply transitive;[exact BY|apply ArithmeticPairSquaring.monotone;get I]]).
 assert (LF:derives G (Le (ArithmeticLiftedEnvironmentSyntax.lifted F) (field w))) by
 (unfold field,ArithmeticLiftedEnvironmentSyntax.lifted,binary,unary;apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;[exact BF|apply reflexive]]).
 assert (Fresh:derives G (ArithmeticCheckerFacts.fact (syntax_table N) (Succ (syntax_bound N)) Scope [Succ n;unary TVar (nc 0)])).
 { eapply (ArithmeticScopeConstructors.leaf _ true _ _ _ _ Zero);[exact (original_model _ _ MN)|apply ArithmeticNumericConstructors.zero;[exact (original_model _ _ MN)|pay BS]|
 apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticOrderDeductions.zero|].
   eapply transitive with (t:=invoke Scope [Succ w;unary TVar (nc 0)]);[|pay BS].
   unfold invoke;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. }
 apply and_intro;[exact SF'|]. eapply ArithmeticHereditaryConstructors.scope_extension;[exact (worker_model _ _ MN)|exact CF|exact Fresh|].
 eapply transitive with (t:=query EnvScope [Succ w;Succ w;field w]);[|pay BW].
 unfold query,invoke;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
Defined.
Definition lift G S N w X n k E F (M:derives G (models S N w X)) (I:derives G (inputs S w n k E))
 (SF:derives G (ArithmeticSupportedLiftResult.shifted S E F)):derives G (lifted N n k E F).
Proof.
 assert (MN:derives G (conditions N)) by (get M).
 assert (BS:derives G (Le (cost w) (syntax_bound N))) by (get M). assert (BW:derives G (Le (cost w) (worker_bound N))) by (get M).
 pose proof (ArithmeticPolynomialEnvironmentTotality.shift_total G (syntax_bound N) (seed w) (syntax_table N) (syntax_bound N) (syntax_table N) X
 (worker_bound N) (worker_table N) n k E (original_model _ _ MN) (original_model _ _ MN) ltac:(get M) (worker_model _ _ MN)
 ltac:(pay BS) ltac:(pay BW) (scope _ _ _ _ _ _ _ _ M I)) as EX.
 pose proof (renaming _ _ Datatypes.S M) as PM;rewrite models_ren in PM.
 pose proof (renaming _ _ Datatypes.S I) as PI;rewrite inputs_ren in PI.
 pose proof (renaming _ _ Datatypes.S SF) as PS;rewrite ArithmeticSupportedLiftResult.shifted_rename in PS.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite lifted_ren.
 eapply (finish_lift _ (rename_parameters Datatypes.S S) (rename_parameters Datatypes.S N) (shift_term w) (shift_term X) _ _ _ _ (Var 0));
 [apply under;exact PM|apply under;exact PI|apply under;exact PS|eapply and_left;apply here|eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here].
Defined.
End ArithmeticFusedRankOneEnvironmentReplay.
Print Assumptions ArithmeticFusedRankOneEnvironmentReplay.lookup.
Print Assumptions ArithmeticFusedRankOneEnvironmentReplay.lift.
