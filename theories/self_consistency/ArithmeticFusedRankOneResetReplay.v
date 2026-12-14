(** Downward replay of the genuine contracted branch of a rank-one
    application. The smaller table is sized from the source data alone.
    Its singleton is constructed in that table before the larger observed
    substitution is opened. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticEquality ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticFormulaActions ArithmeticAdditionOrder ArithmeticClauseFormula ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticHereditaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormalOperations
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedDestinationCarriers ArithmeticWorkerBodyRankOneOrigin ArithmeticVariableListBounds
 ArithmeticElementaryIdentityExport ArithmeticScopePolynomialRecovery ArithmeticScopeCarrier ArithmeticRawNormalRecoverySyntax
 ArithmeticStructuralCallBounds ArithmeticCallSyntax ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticFactTransport
 ArithmeticFusedWorkerStep ArithmeticUniformRawReplacement ArithmeticJointApplicationBounds ArithmeticFusedZeroReentry
 ArithmeticFusedZeroSelection ArithmeticFusedZeroVisibleBudget ArithmeticFusedSmallIdentity ArithmeticTypedSourceSubstitutionExposure
 ArithmeticBinaryConstructors.
Module ArithmeticFusedRankOneResetReplay.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition largest w:=binary GExtend (ArithmeticVariableListBounds.limit w) w.
Definition width w:=ArithmeticFusedZeroSelection.sum [w;Succ w;largest w].
Definition value w:=ArithmeticUniformRawReplacement.size (width w).
Definition cost w:=let a:=width w in let v:=value w in ArithmeticFusedZeroSelection.sum
 [ArithmeticVariableListBounds.limit w;ArithmeticScopePolynomialRecovery.capacity (ArithmeticScopeCarrier.scope_limit a);
 query Push [Zero;w;w;largest w]; query EnvScope [w;Succ w;largest w];v;ArithmeticJointApplicationBounds.limit v;
 ArithmeticRawNormalRecoverySyntax.limit (ArithmeticFusedZeroReentry.scope_limit a);ArithmeticFusedWorkerStep.sub Zero w w w v;
 query Apply [Succ Zero;w;w;w;v]].
Definition room N w:=And (Le (cost w) (syntax_bound N)) (And (Le (cost w) (worker_bound N)) (Le (cost w) (normal_bound N))).
Definition input S N w n t u v:=And (conditions S) (And (conditions N)
 (And (Le (syntax_bound N) (syntax_bound S)) (And (Le (worker_bound N) (worker_bound S))
 (And (room N w) (And (Le n w) (And (Le t w) (And (Le u w)
 (And (ArithmeticCheckerFacts.fact (syntax_table S) (Succ (syntax_bound S)) Scope [Succ n;t])
 (And (ArithmeticHereditaryNormalSyntax.normal S n u) (ArithmeticHereditaryFacts.fact (worker_table S) (Succ (worker_bound S)) SubstituteForm [Zero;Zero;n;t;u;v])))))))))).
Definition replayed N w n t u v:=And (Le v (value w))
 (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) SubstituteForm [Zero;Zero;n;t;u;v]).
Lemma largest_ren w f:rename_term f (largest w)=largest (rename_term f w).
Proof. unfold largest;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticVariableListBounds.limit_rename;reflexivity. Qed.
Lemma width_ren w f:rename_term f (width w)=width (rename_term f w).
Proof. unfold width;cbn [ArithmeticFusedZeroSelection.sum fold_right rename_term];rewrite largest_ren;reflexivity. Qed.
Lemma value_ren w f:rename_term f (value w)=value (rename_term f w).
Proof. unfold value;rewrite ArithmeticUniformRawReplacement.size_rename,width_ren;reflexivity. Qed.
Lemma cost_ren w f:rename_term f (cost w)=cost (rename_term f w).
Proof. unfold cost;cbn [ArithmeticFusedZeroSelection.sum fold_right rename_term];rewrite ArithmeticVariableListBounds.limit_rename,
 ArithmeticScopePolynomialRecovery.capacity_rename,ArithmeticScopeCarrier.scope_limit_rename,ArithmeticJointApplicationBounds.limit_rename,
 ArithmeticRawNormalRecoverySyntax.limit_rename,ArithmeticFusedZeroReentry.scope_limit_rename;unfold ArithmeticFusedWorkerStep.sub,query;
 rewrite !ArithmeticCallSyntax.invoke_rename;cbn [map rename_term];rewrite !largest_ren,width_ren,value_ren;reflexivity. Qed.
Lemma input_ren S N w n t u v f:rename_formula f (input S N w n t u v)=input (rename_parameters f S) (rename_parameters f N)
 (rename_term f w) (rename_term f n) (rename_term f t) (rename_term f u) (rename_term f v).
Proof. unfold input,room;cbn [rename_formula];rewrite !conditions_rename,cost_ren,ArithmeticCheckerFacts.fact_rename,
 ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Lemma replayed_ren N w n t u v f:rename_formula f (replayed N w n t u v)=replayed (rename_parameters f N)
 (rename_term f w) (rename_term f n) (rename_term f t) (rename_term f u) (rename_term f v).
Proof. unfold replayed;cbn [rename_formula];rewrite value_ren,ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Local Ltac get X:=first [exact X|exact (and_left _ _ _ X)|let h:=fresh in pose proof (and_right _ _ _ X) as h;get h].
Local Ltac pay X:=eapply transitive;[|exact X];unfold cost;ArithmeticFusedZeroSelection.pick.
Local Ltac heads:=unfold ArithmeticFusedWorkerStep.sub,query,ArithmeticCheckerProgram.invoke;
 repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
Definition concrete G S N w n t u v I (H:derives G (input S N w n t u v))
 (BI:derives G (Le I (ArithmeticVariableListBounds.limit w)))
 (ID:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) Identity [n;I]))
 (SI:derives G (scoped N n n I)):derives G (replayed N w n t u v).
Proof.
 assert (MS:derives G (conditions S)) by (get H). assert (MN:derives G (conditions N)) by (get H).
 assert (BS:derives G (Le (syntax_bound N) (syntax_bound S))) by (get H).
 assert (BW:derives G (Le (worker_bound N) (worker_bound S))) by (get H).
 assert (Room:derives G (room N w)) by (get H).
 assert (CS:derives G (Le (cost w) (syntax_bound N))) by (get Room).
 assert (CW:derives G (Le (cost w) (worker_bound N))) by (get Room).
 assert (CN:derives G (Le (cost w) (normal_bound N))) by (get Room).
 assert (BN:derives G (Le n w)) by (get H). assert (BT:derives G (Le t w)) by (get H).
 assert (BU:derives G (Le u w)) by (get H).
 assert (SF:derives G (ArithmeticHereditaryFacts.fact (worker_table S) (Succ (worker_bound S)) SubstituteForm [Zero;Zero;n;t;u;v])) by (get H).
 assert (nW:derives G (Le n (worker_bound S))) by exact (ArithmeticJointApplicationBounds.worker_field G S SubstituteForm [Zero;Zero;n;t;u;v] 2 SF).
 assert (uW:derives G (Le u (worker_bound S))) by exact (ArithmeticJointApplicationBounds.worker_field G S SubstituteForm [Zero;Zero;n;t;u;v] 4 SF).
 pose proof (ArithmeticWorkerBodyRankOneOrigin.scoped G S n u MS nW uW ltac:(get H)) as Us.
 assert (WW:derives G (Le w (width w))) by (unfold width;ArithmeticFusedZeroSelection.pick).
 assert (Ut:derives G (ArithmeticCheckerFacts.fact (syntax_table N) (Succ (syntax_bound N)) Scope [n;u])).
 { eapply (ArithmeticScopePolynomialRecovery.from_fields _ _ _ _ _ (width w));[exact (original_model _ _ MS)|exact (original_model _ _ MN)|
 pay CS|exact Us|exact (transitive _ _ _ _ BN WW)|exact (transitive _ _ _ _ BU WW)]. }
 pose (E:=binary GExtend I u).
 assert (BE:derives G (Le E (largest w))) by (unfold E,largest,binary,unary;apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;assumption]).
 assert (BK:derives G (Le (Succ n) (Succ w))) by (apply ArithmeticSuccessorDeductions.successor_monotone;exact BN).
 assert (PU:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) Push [Zero;n;u;E])).
 { eapply ArithmeticHereditaryConstructors.push_zero;[exact (worker_model _ _ MN)|exact ID|].
   eapply transitive with (t:=query Push [Zero;w;w;largest w]);[heads|pay CW]. }
 assert (ES:derives G (scoped N n (Succ n) E)).
 { eapply ArithmeticHereditaryConstructors.scope_extension;[exact (worker_model _ _ MN)|exact SI|exact Ut|].
   eapply transitive with (t:=query EnvScope [w;Succ w;largest w]);[heads|pay CW]. }
 pose proof (ArithmeticTypedDestinationCarriers.worker G N S Identity [n;I] MN MS BS BW ID) as IS.
 pose proof (ArithmeticTypedDestinationCarriers.worker G N S Push [Zero;n;u;E] MN MS BS BW PU) as PS.
 pose proof (ArithmeticTypedDestinationCarriers.worker G N S EnvScope [n;Succ n;E] MN MS BS BW ES) as SE.
 pose proof (ArithmeticTypedSourceSubstitutionExposure.replace _ _ _ _ _ Zero n I u t v (original_model _ _ MS) (worker_model _ _ MS) IS SF) as HR.
 pose proof (ArithmeticHereditaryNormalOperations.push_normal G S Zero n u E MS ltac:(get H) PS) as EN.
 assert (NE:derives G (ArithmeticHereditaryNormalSyntax.environment S n E)).
 { eapply ArithmeticFactTransport.transport;[|exact EN];split;[apply ArithmeticAdditionOrder.left_zero|split;[apply eq_reflexivity|exact tt]]. }
 assert (Rs:derives G (ArithmeticFusedZeroReentry.reserve N (width w))) by (apply and_intro;[pay CS|apply and_intro;[pay CW|pay CN]]).
 assert (wN:derives G (Le n (width w))) by (eapply transitive;[exact BN|exact WW]).
 assert (wK:derives G (Le (Succ n) (width w))) by (eapply transitive;[exact BK|unfold width;ArithmeticFusedZeroSelection.pick]).
 assert (wE:derives G (Le E (width w))) by (eapply transitive;[exact BE|unfold width;ArithmeticFusedZeroSelection.pick]).
 assert (wT:derives G (Le t (width w))) by (eapply transitive;[exact BT|exact WW]).
 assert (HRN:derives G (replaced N Zero n E t v)).
 { eapply (ArithmeticFusedZeroReentry.recover G S N (width w) n (Succ n) E t v).
   apply and_intro;[exact MS|apply and_intro;[exact MN|apply and_intro]].
   - apply and_intro;[exact (original_model _ _ MS)|apply and_intro;[exact (worker_model _ _ MS)|]].
     apply and_intro;[exact SE|apply and_intro;[get H|apply and_intro;[exact wN|apply and_intro;[exact wK|apply and_intro;assumption]]]].
   - apply and_intro;[exact HR|apply and_intro;[exact NE|apply and_intro;[exact Rs|apply and_intro;assumption]]]. }
 assert (V:derives G (Le v (value w))).
 { eapply (ArithmeticFusedZeroVisibleBudget.bound G S (width w) n (Succ n) E t v);[exact MS|exact SE|get H|exact HR|
   eapply transitive;[|exact BS];pay CS|eapply transitive;[|exact BW];pay CW|exact wN|exact wK|exact wE|exact wT]. }
 apply and_intro;[exact V|]. eapply (ArithmeticFusedWorkerStep.body_sub _ N Zero n E t u v);[exact MN|exact PU|exact HRN|].
 eapply transitive with (t:=ArithmeticFusedWorkerStep.sub Zero w w w (value w));[heads|pay CW].
Defined.
Definition substitute G S N w n t u v (H:derives G (input S N w n t u v)):derives G (replayed N w n t u v).
Proof.
 assert (MN:derives G (conditions N)) by (get H).
 pose proof (ArithmeticElementaryIdentityExport.limit_monotone G n w ltac:(get H)) as WB.
 assert (Room:derives G (room N w)) by (get H).
 assert (CS:derives G (Le (cost w) (syntax_bound N))) by (get Room).
 assert (CW:derives G (Le (cost w) (worker_bound N))) by (get Room).
 pose proof (ArithmeticFusedSmallIdentity.bounded_identity G _ _ _ _ n (original_model _ _ MN) (worker_model _ _ MN)
 ltac:(eapply transitive;[exact WB|pay CS]) ltac:(eapply transitive;[exact WB|pay CW])) as EX.
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite input_ren in PH.
 pose proof (renaming _ _ Datatypes.S WB) as PB;cbn [rename_formula] in PB;rewrite !ArithmeticVariableListBounds.limit_rename in PB.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite replayed_ren.
 eapply (concrete _ (rename_parameters Datatypes.S S) (rename_parameters Datatypes.S N) _ _ _ _ _ (Var 0));
 [relax PH|eapply transitive;[|relax PB];unfold shift_term;rewrite <-ArithmeticVariableListBounds.limit_rename;eapply and_left;apply here|
 eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here].
Defined.
Definition beta G S N w n ann t u v (H:derives G (input S N w n t u v))
 (F:derives G (Le (binary TLam ann t) w)):derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) Apply [Succ Zero;n;binary TLam ann t;u;v]).
Proof.
 pose proof (substitute _ _ _ _ _ _ _ _ H) as HS. pose proof (and_left _ _ _ HS) as BV.
 assert (MN:derives G (conditions N)) by (get H). assert (Room:derives G (room N w)) by (get H). assert (CW:derives G (Le (cost w) (worker_bound N))) by (get Room).
 assert (BN:derives G (Le n w)) by (get H). assert (BU:derives G (Le u w)) by (get H).
 eapply ArithmeticHereditaryConstructors.apply_beta;[exact (worker_model _ _ MN)|eapply and_right;exact HS|].
 eapply transitive with (t:=query Apply [Succ Zero;w;w;w;value w]);[heads|pay CW].
Defined.
End ArithmeticFusedRankOneResetReplay.
Print Assumptions ArithmeticFusedRankOneResetReplay.substitute.
Print Assumptions ArithmeticFusedRankOneResetReplay.beta.
