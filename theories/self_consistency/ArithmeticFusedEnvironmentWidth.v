(** The rank-one image of an original declaration has a data-only bound.
    A lookup value lies in the given environment code, and its classifier
    is an actual rank-one replacement of a source-bounded declaration. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticHereditaryNormal ArithmeticTypedEnvironmentSyntax ArithmeticJointEnvironment ArithmeticJointApplicationBounds ArithmeticEnvironmentLookupReconstruction ArithmeticScopeCarrier ArithmeticLookupScope
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticFusedRankOneReplaceBound ArithmeticWorkerBodyRankOneResult ArithmeticWorkerBodyRankOneOrigin.
Module ArithmeticFusedEnvironmentWidth.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module J:=ArithmeticJointEnvironment.ArithmeticJointEnvironment.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation ctx O k C:=(ArithmeticCheckerFacts.fact (syntax_table O) (Succ (syntax_bound O)) Context [k;C]).
Local Abbreviation sc O k t:=(ArithmeticCheckerFacts.fact (syntax_table O) (Succ (syntax_bound O)) Scope [k;t]).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let Q:=constr:(and_right _ _ _ H) in field Q].
Definition limit m:=Add m (ArithmeticWorkerBodyRankOneResult.code m).
Lemma limit_ren m f:rename_term f (limit m)=limit (rename_term f m).
Proof. unfold limit;cbn [rename_term];rewrite ArithmeticWorkerBodyRankOneResult.code_rename;reflexivity. Qed.
Lemma limit_sub m f:subst_term f (limit m)=limit (subst_term f m).
Proof. unfold limit;cbn [subst_term];rewrite ArithmeticWorkerBodyRankOneResult.code_subst;reflexivity. Qed.
Definition ready O N m k C n E:=And (conditions O) (And (conditions N) (And (Le (ArithmeticScopeCarrier.scope_limit (syntax_bound O)) (syntax_bound N))
 (And (ctx O k C) (And (Le (syntax_bound O) m) (And (Le n m) (Le E m)))))).
Lemma ready_ren O N m k C n E f:rename_formula f (ready O N m k C n E)=ready (rename_parameters f O) (rename_parameters f N) (rename_term f m) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f E).
Proof. unfold ready;cbn [rename_formula];rewrite !conditions_rename,ArithmeticScopeCarrier.scope_limit_rename,ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Definition resized G O N T m k C n D E i A u V L (M:derives G (ready O N m k C n E)) (S:derives G (J.environment O N T L one k C n D E))
 (LK:derives G (lookup O C i A)) (U:derives G (J.value O N T one k C n D E i A u V)):
 derives G (J.witness O N T (limit m) one k C n D E i A).
Proof. assert (MO:derives G (conditions O)) by (field M). assert (MN:derives G (conditions N)) by (field M).
 assert (R:derives G (replaced N one n E A V)) by (field U).
 pose proof (ArithmeticHereditaryNormal.replace_normal _ N one n E A V MN R ltac:(field S)) as NF.
 assert (VA:derives G (sc N n V)) by (eapply (ArithmeticWorkerBodyRankOneOrigin.scoped _ N n V);[exact MN|exact (ArithmeticJointApplicationBounds.worker_field _ N ArithmeticHereditaryProgram.Replace [one;n;E;A;V] 1 R)|exact (ArithmeticJointApplicationBounds.worker_field _ N ArithmeticHereditaryProgram.Replace [one;n;E;A;V] 4 R)|exact NF]).
 assert (SA:derives G (sc N k A)) by (eapply ArithmeticLookupScope.scope_lookup;[field M|exact (original_model _ _ MO)|exact (original_model _ _ MN)|field M|exact LK]).
 eapply (J.witness_intro _ O N T (limit m) one k C n D E i A u V);try (field U).
 - eapply transitive;[eapply transitive with (t:=E);[apply ArithmeticCallBounds.forget_successor;eapply (ArithmeticEnvironmentLookupReconstruction.value_bound _ _ _ _ _ E i u);[exact (worker_model _ _ MN)|field U]|field M]|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
   eapply (ArithmeticFusedRankOneReplaceBound.bound _ (syntax_bound N) (syntax_table N) (worker_bound N) (worker_table N) m n k E A V).
   unfold ArithmeticFusedRankOneReplaceBound.input;do 7 (apply and_intro;[first [exact (original_model _ _ MN)|exact (worker_model _ _ MN)|exact SA|exact VA|field S|field M]|]).
   apply and_intro;[eapply transitive with (t:=syntax_bound O);[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ Lookup [C;i;A] 2 LK)|field M]|exact R].
Defined.
Definition one_entry G O N T m k C n D E i A L (M:derives G (ready O N m k C n E)) (S:derives G (J.environment O N T L one k C n D E))
 (I:derives G (Le (Succ i) k)) (LK:derives G (lookup O C i A)):derives G (J.witness O N T (limit m) one k C n D E i A).
Proof. pose proof (push 2 L G _ M) as MM;unfold raise in MM;rewrite ready_ren in MM. pose proof (push 2 L G _ S) as SS;unfold raise in SS;rewrite J.environment_rename in SS.
 pose proof (push 2 L G _ LK) as LL;unfold raise in LL;rewrite lookup_rename in LL. eapply (eliminate 2 L);[|exact (J.use G O N T L one k C n D E i A S I LK)].
 unfold raise;rewrite J.witness_rename,limit_ren;eapply (resized _ (up_parameters 2 O) (up_parameters 2 N) (up_parameters 2 T) _ _ _ _ _ _ _ _ (Var 1) (Var 0) (up 2 L));[apply under;exact MM|apply under;exact SS|apply under;exact LL|apply here].
Defined.
Theorem repack G O N T m k C n D E L (M:derives G (ready O N m k C n E)) (S:derives G (J.environment O N T L one k C n D E)):
 derives G (J.environment O N T (limit m) one k C n D E).
Proof. apply and_intro;[field S|apply and_intro;[field S|]]. pose (b:=syntax_bound O).
 pose proof (push 2 b G _ M) as MM;unfold raise in MM;rewrite ready_ren in MM. pose proof (push 2 b G _ S) as SS;unfold raise in SS;rewrite J.environment_rename in SS.
 apply introduce,imp_intro,imp_intro;unfold up;rewrite limit_ren. eapply (one_entry _ (up_parameters 2 O) (up_parameters 2 N) (up_parameters 2 T) _ _ _ _ _ _ _ _ (up 2 L));[apply under,under;exact MM|apply under,under;exact SS|apply under,here|apply here].
Qed.
End ArithmeticFusedEnvironmentWidth.
Print Assumptions ArithmeticFusedEnvironmentWidth.repack.
