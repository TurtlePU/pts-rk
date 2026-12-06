(** Assemble the actual two binder transitions from replacement induction
    hypotheses in one worker. The hidden classifier chosen by the body and
    the one computed separately for the product agree by functionality. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticHereditaryFunctionSetup ArithmeticHereditaryFunctionLeaves ArithmeticHereditaryFunctionality
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax ArithmeticLiftedEnvironmentSyntax
 ArithmeticSupportedLiftResult ArithmeticJointStructuralCases ArithmeticStandardBetaBounds
 ArithmeticFusedWorkerRow ArithmeticFusedWorkerLeaves ArithmeticFusedDomainQuotation ArithmeticPolynomialWorkerScope
 ArithmeticQuoteOutputSyntax ArithmeticQuoteEnvelopes ArithmeticStructuralCallBounds ArithmeticArgumentPruning
 ArithmeticBoundedWorkerLimitActions ArithmeticTreeCodes.
Module ArithmeticFusedBinderAssembly.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition worker N:=ArithmeticHereditaryFunctionSetup.HereditaryFunctionParameters
 (syntax_bound N) (worker_bound N) (syntax_table N) (worker_table N).
Definition functional G N (H:derives G (conditions N)) : derives G (ArithmeticHereditaryFunctionSetup.conditions (worker N)).
Proof. apply and_intro;[exact (original_model G N H)|exact (worker_model G N H)]. Defined.
Definition point P N:=ArithmeticTypedReplacementSyntax.point P N (worker_bound N) (worker_table N).
Definition result P N X:=ArithmeticTypedReplacementSyntax.result P N X (worker_bound N) (worker_table N).
Definition read N n u d:=ArithmeticNormalizedFacts.fact (normal_table N) (Succ (normal_bound N)) ArithmeticNormalizedProgram.ReadN [n;u;d;u].
Definition grade N a i:=fact (syntax_table N) (Succ (syntax_bound N)) Natural [a;i].
Definition maximum N a b c:=fact (syntax_table N) (Succ (syntax_bound N)) Maximum [Succ a;b;c].
Definition typed_classifier G N n D t A B (HE:derives G (Eq A B))
 (HT:derives G (typing N n D t A)):derives G (typing N n D t B).
Proof. eapply ArithmeticFactTransport.transport;[|exact HT].
 do 3 (split;[apply eq_reflexivity|]);split;[exact HE|exact tt]. Defined.
Definition at_sort G P N r k C n D E A a X V (MN:derives G (conditions N))
 (H:derives G (point P N r k C n D E A (unary TSort a) X V)) :
 derives G (typing N n D X (unary TSort a)).
Proof. eapply typed_classifier;[apply symmetry;eapply (ArithmeticHereditaryFunctionLeaves.sort_value _ (worker N));
 [exact (functional _ _ MN)|eapply and_left;eapply and_right;exact H]|eapply and_left;do 2 eapply and_right;exact H]. Defined.
Definition align G P N r k C n D E t A a u V X K (MN:derives G (conditions N))
 (HT:derives G (point P N r k C n D E t A u V))
 (HC:derives G (point P N r k C n D E A a X K)) : derives G (typing N n D u X).
Proof. eapply typed_classifier;[eapply (ArithmeticHereditaryFunctionality.replace_unique _ (worker N));
 [exact (functional _ _ MN)|eapply and_left;eapply and_right;exact HT|eapply and_left;exact HC]|
 eapply and_left;do 2 eapply and_right;exact HT]. Defined.
Definition node_bound G tag X Y H B (BX:derives G (Le X H)) (BY:derives G (Le Y H))
 (SP:derives G (Le (binary tag H H) B)) : derives G (Le (binary tag X Y) B).
Proof. eapply transitive;[exact (ArithmeticStandardBetaBounds.binary_monotone _ _ _ _ _ _ BX BY)|exact SP]. Defined.
Definition product_at_read G P N H B r k C n D E A T X V U K Y d a av b bv c cv
 (MN:derives G (conditions N)) (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N n E))
 (SH:derives G (ArithmeticSupportedLiftResult.shifted N E Y))
 (HA:derives G (point P N r k C n D E A (unary TSort a) X V))
 (HT:derives G (point P N r (Succ k) (binary GExtend C A) (Succ n) (binary GExtend D X)
   (ArithmeticLiftedEnvironmentSyntax.lifted Y) T (unary TSort b) U K))
 (NA:derives G (grade N a av)) (NB:derives G (grade N b bv)) (NC:derives G (grade N c cv))
 (MX:derives G (maximum N av bv cv)) (RD:derives G (read N n X d))
 (BX:derives G (Le X H)) (BU:derives G (Le U H)) (SP:derives G (Le (binary TPi H H) B))
 (HR:derives G (ArithmeticFusedWorkerRow.room N B r n D E (binary TPi A T) (unary TSort c))) :
 derives G (result P N B r k C n D E (binary TPi A T) (unary TSort c)).
Proof.
 pose proof (node_bound G TPi X U H B BX BU SP) as BP.
 pose proof (and_left _ _ _ (and_right _ _ _ HR)) as BS.
 eapply (ArithmeticJointStructuralCases.product G P N N B r k C n D E A T X U Y d a av b bv c cv);
 [exact MN|exact MN|apply reflexive|apply reflexive|exact NE|eapply and_left;exact HA|exact SH|
 eapply and_left;exact HT|eapply at_sort;[exact MN|exact HA]|eapply at_sort;[exact MN|exact HT]|exact RD|
 exact NA|exact NB|exact NC|exact MX| | |exact BP|exact BS|].
 - eapply ArithmeticFusedWorkerLeaves.replace_fit;[eapply and_left;do 2 eapply and_right;exact HR|exact BP].
 - eapply ArithmeticFusedWorkerLeaves.replace_fit;[eapply and_left;do 3 eapply and_right;exact HR|exact BS].
 - eapply ArithmeticFusedWorkerLeaves.typing_fit;[do 4 eapply and_right;exact HR|exact BP|exact BS].
Defined.
Definition lambda_at_read G P N H B r k C n D E A T t X V U K u W Y d a av b bv
 (MN:derives G (conditions N)) (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N n E))
 (SH:derives G (ArithmeticSupportedLiftResult.shifted N E Y))
 (HA:derives G (point P N r k C n D E A (unary TSort a) X V))
 (HT:derives G (point P N r (Succ k) (binary GExtend C A) (Succ n) (binary GExtend D X)
   (ArithmeticLiftedEnvironmentSyntax.lifted Y) T (unary TSort b) U K))
 (Hu:derives G (point P N r (Succ k) (binary GExtend C A) (Succ n) (binary GExtend D X)
   (ArithmeticLiftedEnvironmentSyntax.lifted Y) t T u W))
 (NA:derives G (grade N a av)) (NB:derives G (grade N b bv)) (RD:derives G (read N n X d))
 (BX:derives G (Le X H)) (BU:derives G (Le U H)) (Bu:derives G (Le u H))
 (SP:derives G (Le (binary TPi H H) B)) (SL:derives G (Le (binary TLam H H) B))
 (HR:derives G (ArithmeticFusedWorkerRow.room N B r n D E (binary TLam A t) (binary TPi A T))) :
 derives G (result P N B r k C n D E (binary TLam A t) (binary TPi A T)).
Proof.
 pose proof (node_bound G TPi X U H B BX BU SP) as BP.
 pose proof (node_bound G TLam X u H B BX Bu SL) as BL.
 eapply (ArithmeticJointStructuralCases.abstraction G P N N B r k C n D E A T t X U u Y d a av b bv);
 [exact MN|exact MN|apply reflexive|apply reflexive|exact NE|eapply and_left;exact HA|exact SH|
 eapply and_left;exact HT|eapply and_left;exact Hu|eapply at_sort;[exact MN|exact HA]|
 eapply at_sort;[exact MN|exact HT]|eapply align;[exact MN|exact Hu|exact HT]|
 eapply and_left;do 3 eapply and_right;exact HT|exact RD|exact NA|exact NB| | |exact BL|exact BP|].
 - eapply ArithmeticFusedWorkerLeaves.replace_fit;[eapply and_left;do 3 eapply and_right;exact HR|exact BP].
 - eapply ArithmeticFusedWorkerLeaves.replace_fit;[eapply and_left;do 2 eapply and_right;exact HR|exact BL].
 - eapply ArithmeticFusedWorkerLeaves.typing_fit;[do 4 eapply and_right;exact HR|exact BL|exact BP].
Defined.

(** Push a concrete premise through the existential readback witness. *)
Local Ltac move_premise H :=
 let V:=fresh "shifted" in
 pose proof (renaming _ _ Datatypes.S H) as V;
 unfold point,grade,maximum in V;
 repeat first [rewrite conditions_rename in V
 |rewrite ArithmeticHereditaryNormalSyntax.environment_rename in V
 |rewrite ArithmeticSupportedLiftResult.shifted_rename in V
 |rewrite ArithmeticTypedReplacementSyntax.point_rename in V
 |rewrite ArithmeticFusedWorkerRow.room_rename in V
 |rewrite fact_rename in V
 |rewrite ArithmeticArgumentPruning.unary_rename in V
 |rewrite ArithmeticBoundedWorkerLimitActions.binary_rename in V
 |rewrite ArithmeticLiftedEnvironmentSyntax.lifted_rename in V
 |progress cbn [rename_formula rename_term map] in V];
 apply under;exact V.
Definition product G P N H B r k C n D E A T X V U K Y a av b bv c cv
 (MN:derives G (conditions N)) (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N n E))
 (SH:derives G (ArithmeticSupportedLiftResult.shifted N E Y))
 (HA:derives G (point P N r k C n D E A (unary TSort a) X V))
 (HT:derives G (point P N r (Succ k) (binary GExtend C A) (Succ n) (binary GExtend D X)
   (ArithmeticLiftedEnvironmentSyntax.lifted Y) T (unary TSort b) U K))
 (NA:derives G (grade N a av)) (NB:derives G (grade N b bv)) (NC:derives G (grade N c cv))
 (MX:derives G (maximum N av bv cv)) 
 (BX:derives G (Le X H)) (BU:derives G (Le U H)) (SP:derives G (Le (binary TPi H H) B))
 (BN:derives G (Le n H)) (CS:derives G (Le (ArithmeticPolynomialWorkerScope.capacity H) (syntax_bound N)))
 (CR:derives G (Le (ArithmeticFusedDomainQuotation.capacity H) (normal_bound N)))
 (HR:derives G (ArithmeticFusedWorkerRow.room N B r n D E (binary TPi A T) (unary TSort c))) :
 derives G (result P N B r k C n D E (binary TPi A T) (unary TSort c)).
Proof.
 pose proof (ArithmeticFusedDomainQuotation.quote G N H n X MN CS CR BN BX
   (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HA))))) as Q.
 eapply ex_elim;[exact Q|].
 unfold shift_formula,result;rewrite ArithmeticTypedReplacementSyntax.result_rename;
 rewrite !ArithmeticBoundedWorkerLimitActions.binary_rename,?ArithmeticArgumentPruning.unary_rename.
 eapply (product_at_read _ (rename_parameters Datatypes.S P) (rename_parameters Datatypes.S N) (shift_term H) (shift_term B) (shift_term r) (shift_term k) (shift_term C) (shift_term n) (shift_term D) (shift_term E) (shift_term A) (shift_term T) (shift_term X) (shift_term V) (shift_term U) (shift_term K) (shift_term Y) (Var 0) (shift_term a) (shift_term av) (shift_term b) (shift_term bv) (shift_term c) (shift_term cv));
 [move_premise MN|move_premise NE|move_premise SH|move_premise HA|move_premise HT|move_premise NA|move_premise NB|move_premise NC|move_premise MX|do 2 eapply and_right;apply here|move_premise BX|move_premise BU|move_premise SP|move_premise HR].
Defined.
Definition lambda G P N H B r k C n D E A T t X V U K u W Y a av b bv
 (MN:derives G (conditions N)) (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N n E))
 (SH:derives G (ArithmeticSupportedLiftResult.shifted N E Y))
 (HA:derives G (point P N r k C n D E A (unary TSort a) X V))
 (HT:derives G (point P N r (Succ k) (binary GExtend C A) (Succ n) (binary GExtend D X)
   (ArithmeticLiftedEnvironmentSyntax.lifted Y) T (unary TSort b) U K))
 (Hu:derives G (point P N r (Succ k) (binary GExtend C A) (Succ n) (binary GExtend D X)
   (ArithmeticLiftedEnvironmentSyntax.lifted Y) t T u W))
 (NA:derives G (grade N a av)) (NB:derives G (grade N b bv)) 
 (BX:derives G (Le X H)) (BU:derives G (Le U H)) (Bu:derives G (Le u H))
 (SP:derives G (Le (binary TPi H H) B)) (SL:derives G (Le (binary TLam H H) B))
 (BN:derives G (Le n H)) (CS:derives G (Le (ArithmeticPolynomialWorkerScope.capacity H) (syntax_bound N)))
 (CR:derives G (Le (ArithmeticFusedDomainQuotation.capacity H) (normal_bound N)))
 (HR:derives G (ArithmeticFusedWorkerRow.room N B r n D E (binary TLam A t) (binary TPi A T))) :
 derives G (result P N B r k C n D E (binary TLam A t) (binary TPi A T)).
Proof.
 pose proof (ArithmeticFusedDomainQuotation.quote G N H n X MN CS CR BN BX
   (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HA))))) as Q.
 eapply ex_elim;[exact Q|].
 unfold shift_formula,result;rewrite ArithmeticTypedReplacementSyntax.result_rename;
 rewrite !ArithmeticBoundedWorkerLimitActions.binary_rename,?ArithmeticArgumentPruning.unary_rename.
 eapply (lambda_at_read _ (rename_parameters Datatypes.S P) (rename_parameters Datatypes.S N) (shift_term H) (shift_term B) (shift_term r) (shift_term k) (shift_term C) (shift_term n) (shift_term D) (shift_term E) (shift_term A) (shift_term T) (shift_term t) (shift_term X) (shift_term V) (shift_term U) (shift_term K) (shift_term u) (shift_term W) (shift_term Y) (Var 0) (shift_term a) (shift_term av) (shift_term b) (shift_term bv));
 [move_premise MN|move_premise NE|move_premise SH|move_premise HA|move_premise HT|move_premise Hu|move_premise NA|move_premise NB|do 2 eapply and_right;apply here|move_premise BX|move_premise BU|move_premise Bu|move_premise SP|move_premise SL|move_premise HR].
Defined.
End ArithmeticFusedBinderAssembly.
Print Assumptions ArithmeticFusedBinderAssembly.product.
Print Assumptions ArithmeticFusedBinderAssembly.lambda.
