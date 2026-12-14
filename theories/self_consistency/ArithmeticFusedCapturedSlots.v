(** Residual validity for every typed lookup in an actual captured environment. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryProgram
 ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryInversion
 ArithmeticTypingFunctionality ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments
 ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticFusedInsertionPaths ArithmeticFusedScopedPaths ArithmeticFusedResidualObservation ArithmeticFusedResidualVariable
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureGuardedCompletion
 ArithmeticFusedCapturedNumerics ArithmeticFusedCapturedLeafPaths ArithmeticFusedGradedLookup ArithmeticFusedResidualResult
 ArithmeticDigitSubstitution ArithmeticDomainDeductions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseRenaming
 ArithmeticRelativeHornSyntax ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentViews ArithmeticVariableEnvironmentImages
 ArithmeticEnvironmentLookupFunctionality ArithmeticTypedVariable ArithmeticOffsetIdentityEnvironment ArithmeticOffsetIdentityEntry ArithmeticFusedFutureOffsetEntries ArithmeticOffsetEnvironmentBridge
 ArithmeticFusedSpineDuplicate ArithmeticIdentityReplaceOperations ArithmeticFusedLookupRecovery
 ArithmeticWorkerConstructionSetup ArithmeticFusedCapturedMemory ArithmeticFusedFutureOffsetVariables ArithmeticWorkerBodyParallelHead.
Module ArithmeticFusedCapturedSlots.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module V:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Local Abbreviation n0:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation valid W0 seed g n D x A:=(V.validity W0 seed g (n0 Zero n D x A)).
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation var:=(unary TVar).
Local Abbreviation K0 s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].

Definition point K J Q seed g n D E i x A:=Imp (get K E i x)
 (Imp (typing J n D x A) (valid Q seed g n D x A)).
Definition box K J:=Add (worker_bound K) (normal_bound J).
Definition slots K J Q seed g n D E:=alls 3 (box K J) (point (up_parameters 3 K) (up_parameters 3 J)
 (W.up0 3 Q) (up 3 seed) (up 3 g) (up 3 n) (up 3 D) (up 3 E) (Var 2) (Var 1) (Var 0)).
Lemma point_ren K J Q seed g n D E i x A f:rename_formula f (point K J Q seed g n D E i x A)=
 point (rename_parameters f K) (rename_parameters f J) (W.ren f Q) (rn f seed) (rn f g) (rn f n) (rn f D)
   (rn f E) (rn f i) (rn f x) (rn f A).
Proof. unfold point;cbn [rename_formula];rewrite get_rename,typing_rename,V.validity_ren,ArithmeticFusedInsertionPaths.node_ren;reflexivity. Qed.
Lemma point_sub K J Q seed g n D E i x A f:subst_formula f (point K J Q seed g n D E i x A)=
 point (subst_parameters f K) (subst_parameters f J) (W.sub f Q) (sb f seed) (sb f g) (sb f n) (sb f D)
   (sb f E) (sb f i) (sb f x) (sb f A).
Proof. unfold point;cbn [subst_formula];rewrite get_subst,typing_subst,V.validity_sub,ArithmeticFusedScopedPaths.node_sub;reflexivity. Qed.
Lemma slots_ren K J Q seed g n D E f:rename_formula f (slots K J Q seed g n D E)=
 slots (rename_parameters f K) (rename_parameters f J) (W.ren f Q) (rn f seed) (rn f g) (rn f n) (rn f D) (rn f E).
Proof. unfold slots;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,!up_parameters_rename,W.ren_up,
 !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma slots_bounded K J Q seed g n D E:bounded (slots K J Q seed g n D E).
Proof. apply alls_bounded,bounded_imp;[apply get_bounded|apply bounded_imp;[apply typing_bounded|apply V.validity_bounded]]. Qed.
Definition use G K J Q seed g n D E i x A (s:derives G (slots K J Q seed g n D E))
 (get0:derives G (get K E i x)) (ty:derives G (typing J n D x A)):derives G (valid Q seed g n D x A).
Proof.
 pose (a:=fun z=>match z with 0=>A|1=>x|_=>i end).
 assert (bounds:forall z,z<3->derives G (Le (a z) (box K J))).
 { intros [|[|[|z]]] hz;try lia;unfold a,box.
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ _ [n;D;x;A] 3 ty)|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ _ [E;i;x] 2 get0)|apply ArithmeticAdditionCancellation.extend_right].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ _ [E;i;x] 1 get0)|apply ArithmeticAdditionCancellation.extend_right]. }
 pose proof (ArithmeticUniversalBlocks.assigned 3 _ _ _ a bounds s) as v.
 rewrite point_sub,!parameters_assign,W.sub_assign,!ArithmeticLocalAssignments.assign_up in v.
 exact (imp_elim _ _ _ (imp_elim _ _ _ v get0) ty).
Defined.

Definition chosen G J Q seed g n D u X y A (m:derives G (conditions J)) (eq:derives G (Eq u y))
 (typed:derives G (typing J n D u X)) (ret:derives G (valid Q seed g n D u X))
 (actual:derives G (typing J n D y A)):derives G (valid Q seed g n D y A).
Proof.
 assert (ty:derives G (typing J n D y X)).
 { eapply ArithmeticFactTransport.transport;[|exact typed];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact eq|split;[apply eq_reflexivity|exact tt]]]]. }
 pose proof (ArithmeticTypingFunctionality.type_unique _ _ _ _ _ _ _ _ _ _ (original_model _ _ m) (normal_model _ _ m) ty actual) as et.
 eapply (ArithmeticFusedResidualVariable.move_root _ Q seed g n D u X);[apply eq_reflexivity|exact eq|exact et|exact ret].
Defined.

Definition added G K J Q seed g n D E u X i y A (mk:derives G (conditions K)) (mj:derives G (conditions J))
 (old:derives G (slots K J Q seed g n D E)) (ut:derives G (typing J n D u X)) (uv:derives G (valid Q seed g n D u X))
 (get0:derives G (get K (ext E u) i y)) (yt:derives G (typing J n D y A)):derives G (valid Q seed g n D y A).
Proof.
 pose (wk:=worker_bound K);pose (R:=syntax_table K);pose (d:=Succ (syntax_bound K));pose (T:=worker_table K).
 eapply ArithmeticHereditaryFacts.cases;[|exact (worker_model _ _ mk)|exact get0];split;[|split;[|exact tt]].
 - pose proof (push 2 wk G _ mj) as mm;unfold raise in mm;rewrite conditions_rename in mm.
   pose proof (push 2 wk G _ yt) as yy;unfold raise in yy;rewrite typing_rename in yy.
   pose proof (push 2 wk G _ ut) as uu;unfold raise in uu;rewrite typing_rename in uu.
   pose proof (push 2 wk G _ uv) as vv;unfold raise in vv;rewrite V.validity_ren,ArithmeticFusedInsertionPaths.node_ren in vv.
   unfold ArithmeticRelativeHornCases.branch,raise;rewrite V.validity_ren,ArithmeticFusedInsertionPaths.node_ren.
   match goal with |-derives ?H _=>let args:=constr:(ArithmeticRelativeHornArguments.argument H ArithmeticHereditaryProgram.get_zero R d T (Succ wk) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet)
   [ext (Var 0) (Var 1);Zero;Var 1] [ext E u;i;y]) in
   pose proof (args 0 eq_refl (here _ _)) as he;pose proof (args 2 eq_refl (here _ _)) as hy end.
   cbn [nth] in he;unfold up in he;rewrite ArithmeticBinaryConstructors.binary_rename in he.
   eapply (chosen _ (up_parameters 2 J) (W.up0 2 Q) (up 2 seed) (up 2 g) (up 2 n) (up 2 D) (up 2 u) (up 2 X));
    [apply under;exact mm|eapply ArithmeticEquality.transitivity;[apply symmetry;eapply ArithmeticBinaryConstructors.binary_second;exact he|exact hy]|
     apply under;exact uu|apply under;exact vv|apply under;exact yy].
 - pose proof (push 4 wk G _ old) as oo;unfold raise in oo;rewrite slots_ren in oo.
   pose proof (push 4 wk G _ yt) as yy;unfold raise in yy;rewrite typing_rename in yy.
   unfold ArithmeticRelativeHornCases.branch,raise;rewrite V.validity_ren,ArithmeticFusedInsertionPaths.node_ren.
   match goal with |-derives ?H _=>let ys:=constr:([ext E u;i;y]) in let op:=constr:(ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet) in
   let args:=constr:(ArithmeticRelativeHornArguments.argument H ArithmeticHereditaryProgram.get_successor R d T (Succ wk) op
   [ext (Var 0) (Var 1);Succ (Var 2);Var 3] ys) in
   pose proof (args 0 eq_refl (here _ _)) as he;pose proof (args 2 eq_refl (here _ _)) as hy;
   pose proof (ArithmeticRelativeHornArguments.recursive_premise H ArithmeticHereditaryProgram.get_successor R d T (Succ wk)
     (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvGet ys) 0 op [Var 0;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as smaller end.
   cbn [nth] in he;unfold up in he;rewrite ArithmeticBinaryConstructors.binary_rename in he.
   eapply (use _ (up_parameters 4 K) (up_parameters 4 J) (W.up0 4 Q) _ _ _ _ (up 4 E) (Var 2));
    [apply under;exact oo| |apply under;exact yy].
   eapply ArithmeticFactTransport.transport;[|exact smaller];split;[eapply ArithmeticBinaryConstructors.binary_first;exact he|
     split;[apply eq_reflexivity|split;[exact hy|exact tt]]].
Defined.
Definition append G K J Q seed g n D E u X (mk:derives G (conditions K)) (mj:derives G (conditions J))
 (old:derives G (slots K J Q seed g n D E)) (ut:derives G (typing J n D u X)) (uv:derives G (valid Q seed g n D u X)):
 derives G (slots K J Q seed g n D (ext E u)).
Proof.
 pose (b:=box K J).
 pose proof (push 3 b G _ mk) as mm;unfold raise in mm;rewrite conditions_rename in mm.
 pose proof (push 3 b G _ mj) as jj;unfold raise in jj;rewrite conditions_rename in jj.
 pose proof (push 3 b G _ old) as ss;unfold raise in ss;rewrite slots_ren in ss.
 pose proof (push 3 b G _ ut) as tt0;unfold raise in tt0;rewrite typing_rename in tt0.
 pose proof (push 3 b G _ uv) as vv;unfold raise in vv;rewrite V.validity_ren,ArithmeticFusedInsertionPaths.node_ren in vv.
 unfold slots;apply introduce,imp_intro,imp_intro;unfold up;rewrite ArithmeticBinaryConstructors.binary_rename.
 eapply (added _ (up_parameters 3 K) (up_parameters 3 J) (W.up0 3 Q) (up 3 seed) (up 3 g) (up 3 n) (up 3 D) (up 3 E) (up 3 u) (up 3 X) (Var 2));
  [do 2 apply under;exact mm|do 2 apply under;exact jj|do 2 apply under;exact ss|do 2 apply under;exact tt0|
   do 2 apply under;exact vv|apply under,here|apply here].
Defined.
Definition variable G K J Q seed g n D E a y A (mk:derives G (conditions K)) (old:derives G (slots K J Q seed g n D E))
 (out:derives G (replaced K Zero n E (var a) y)) (ty:derives G (typing J n D y A)):derives G (valid Q seed g n D y A).
Proof.
 pose (wk:=worker_bound K);pose (R:=syntax_table K);pose (d:=Succ (syntax_bound K));pose (T:=worker_table K).
 pose proof (push 6 wk G _ old) as ss;unfold raise in ss;rewrite slots_ren in ss.
 pose proof (push 6 wk G _ ty) as tt0;unfold raise in tt0;rewrite typing_rename in tt0.
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticHereditaryInversion.replace_invert G TVar _ _ _ _ _ Zero n E a y (worker_model _ _ mk) out)].
 split;[|exact tt]. unfold ArithmeticRelativeHornCases.branch,raise;rewrite V.validity_ren,ArithmeticFusedInsertionPaths.node_ren.
 match goal with |-derives ?H _=>let op:=constr:(ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) in
   let xs:=constr:([Zero;n;E;var a;y]) in
   let args:=constr:(ArithmeticRelativeHornArguments.argument H ArithmeticHereditaryProgram.replace_variable R d T (Succ wk) op
      [Var 0;Var 1;Var 2;var (Var 3);Var 5] xs) in
   pose proof (args 2 eq_refl (here _ _)) as he;pose proof (args 4 eq_refl (here _ _)) as hy;
   pose proof (ArithmeticRelativeHornArguments.recursive_premise H ArithmeticHereditaryProgram.replace_variable R d T (Succ wk)
     (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace xs) 0 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet)
     [Var 2;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as get0 end.
 eapply (use _ (up_parameters 6 K) (up_parameters 6 J) (W.up0 6 Q) _ _ _ _ (up 6 E) (Var 4));[apply under;exact ss| |apply under;exact tt0].
 eapply ArithmeticFactTransport.transport;[|exact get0];split;[exact he|split;[apply eq_reflexivity|split;[exact hy|exact tt]]].
Defined.
Definition answer G O s v P Q m q clock k C E a B b r y V0 seed g
 (started:derives G (start s v)) (old:derives G (slots (K0 s) (interpretation s) (worlds s v) seed g (depth v) (context v) E))
 (h:derives G (ArithmeticFusedCapturedMemory.answer_point O (K0 s) (interpretation s) P Q m q clock k C
   (depth v) (context v) E (var a) B b r y V0)):
 derives G (valid (worlds s v) seed g (depth v) (context v) y V0).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ h))) as p.
 eapply variable;[exact (ArithmeticFusedCapturedNumerics.worker_conditions _ _ _ started)|exact old|field p|field p].
Defined.

(** This induction keeps the numeral witness of the list constructor. The
    previously retained non-lambda consequence alone cannot provide it. *)
Module Listed.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Local Abbreviation vars A L i E:=(ArithmeticVariableEnvironmentProgram.fact A (Succ L) i E).
Local Abbreviation get T W E j u:=(ArithmeticHereditaryFacts.fact T (Succ W) EnvGet [E;j;u]).
Local Abbreviation shape:=ArithmeticWorkerBodyParallelHead.variable.
Local Abbreviation ext:=(binary GExtend).
Lemma shape_sub x f:subst_formula f (shape x)=shape (sb f x).
Proof. unfold shape,ArithmeticWorkerBodyParallelHead.variable,BEx;cbn [subst_formula subst_term lift_subst];
 rewrite ArithmeticTypedVariable.unary_subst,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Definition carry G u v (eq:derives G (Eq u v)) (h:derives G (shape u)):derives G (shape v).
Proof. pose proof (eq_subst G u v (shape (Var 0)) eq) as transfer;unfold inst in transfer;rewrite !shape_sub in transfer;exact (transfer h). Defined.
Definition head G B L R A i E u (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
 (H:derives G (vars A L i (ext E u))):derives G (shape u).
Proof. eapply (eliminate 1 L);[|exact (ArithmeticVariableEnvironmentViews.extension_view _ L R (Succ B) A (Succ L) i E u MA H)].
 unfold raise;rewrite ArithmeticWorkerBodyParallelHead.variable_rename.
 eapply ArithmeticWorkerBodyParallelHead.variable_intro;apply symmetry;eapply and_left;apply here.
Defined.
Definition point W L A T E i j u:=Imp (vars A L i E) (Imp (get T W E j u) (shape u)).
Definition at_code W L A T E:=alls 3 (Add W L) (point (up 3 W) (up 3 L) (up 3 A) (up 3 T) (up 3 E) (Var 2) (Var 1) (Var 0)).
Definition property W L A T:=at_code (shift_term W) (shift_term L) (shift_term A) (shift_term T) (Var 0).
Lemma point_ren W L A T E i j u f:rename_formula f (point W L A T E i j u)=point (rename_term f W) (rename_term f L)
 (rename_term f A) (rename_term f T) (rename_term f E) (rename_term f i) (rename_term f j) (rename_term f u).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticVariableEnvironmentProgram.fact_rename,ArithmeticHereditaryFacts.fact_rename,ArithmeticWorkerBodyParallelHead.variable_rename;reflexivity. Qed.
Lemma point_sub W L A T E i j u f:subst_formula f (point W L A T E i j u)=point (subst_term f W) (subst_term f L)
 (subst_term f A) (subst_term f T) (subst_term f E) (subst_term f i) (subst_term f j) (subst_term f u).
Proof. unfold point,ArithmeticHereditaryFacts.fact;cbn [subst_formula];rewrite ArithmeticVariableEnvironmentProgram.fact_subst,ArithmeticCheckerFacts.fact_subst,shape_sub;reflexivity. Qed.
Lemma at_ren W L A T E f:rename_formula f (at_code W L A T E)=at_code (rename_term f W) (rename_term f L) (rename_term f A) (rename_term f T) (rename_term f E).
Proof. unfold at_code;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma at_sub W L A T E f:subst_formula f (at_code W L A T E)=at_code (subst_term f W) (subst_term f L) (subst_term f A) (subst_term f T) (subst_term f E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma at_bounded W L A T E:bounded (at_code W L A T E).
Proof. apply alls_bounded;unfold point;repeat apply bounded_imp;first [apply ArithmeticVariableEnvironmentProgram.fact_bounded|apply ArithmeticHereditaryFacts.fact_bounded|apply bounded_ex;constructor|constructor]. Qed.
Lemma property_inst W L A T E:inst E (property W L A T)=at_code W L A T E.
Proof. unfold inst,property;rewrite at_sub,!instantiate_shift_term;reflexivity. Qed.
Lemma property_ren W L A T f:rename_formula (lift_rename f) (property W L A T)=property (rename_term f W) (rename_term f L) (rename_term f A) (rename_term f T).
Proof. unfold property;rewrite at_ren,!rename_shift;reflexivity. Qed.
Lemma past_property W L A T:past (property W L A T)=before (property (shift_term W) (shift_term L) (shift_term A) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_ren;reflexivity. Qed.
Definition use_at G W L A T E i j u (P:derives G (at_code W L A T E)) (V:derives G (vars A L i E)) (U:derives G (get T W E j u)):derives G (shape u).
Proof.
 pose (f:=fun z=>match z with 0=>u|1=>j|_=>i end).
 assert (B:forall z,z<3->derives G (Le (f z) (Add W L))).
 { intros [|[|[|z]]] H;try lia;unfold f.
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ (slot EnvGet) [E;j;u] 2 U)|apply ArithmeticAdditionCancellation.extend_right].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ (slot EnvGet) [E;j;u] 1 U)|apply ArithmeticAdditionCancellation.extend_right].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Context [i;E] 0 V)|apply ArithmeticDigitBounds.extend_left]. }
 pose proof (ArithmeticUniversalBlocks.assigned 3 _ _ _ f B P) as D;rewrite point_sub,!ArithmeticLocalAssignments.assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ D V) U).
Defined.
Definition prior G W L A T E F (P:derives G (before (property W L A T) E)) (B:derives G (Le (Succ F) E)):derives G (at_code W L A T F).
Proof. pose proof (use_row _ _ _ _ P B) as H;rewrite property_inst in H;exact H. Defined.
Local Abbreviation clause:=ArithmeticEnvironmentLookupFunctionality.clause.
Local Abbreviation index:=ArithmeticEnvironmentLookupFunctionality.index.
Local Abbreviation output:=ArithmeticEnvironmentLookupFunctionality.output.
Local Abbreviation exact_head:=ArithmeticEnvironmentLookupFunctionality.head_exact.
Definition branch_case G step B W L R A T E i j u
 (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
 (P:derives G (before (property W L A T) E)) (V:derives G (vars A L i E)):
 branch (clause step) G W R (Succ B) T (Succ W) (query EnvGet [E;j;u]) (shape u).
Proof.
 unfold branch;set (k:=local_count (body (clause step))) in *.
 pose proof (push k W G _ MA) as PM;unfold raise in PM;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PM.
 pose proof (push k W G _ P) as PP;unfold raise in PP;rewrite before_rename,property_ren in PP.
 pose proof (push k W G _ V) as PV;unfold raise in PV;rewrite ArithmeticVariableEnvironmentProgram.fact_rename in PV.
 unfold raise;cbn [rename_formula];rewrite ArithmeticWorkerBodyParallelHead.variable_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (clause step) R (Succ B) T (Succ W) (slot EnvGet) [ext (Var 0) (Var 1);index step;output step] [E;j;u] 0 (exact_head step) (here _ _)) as HE;
 pose proof (argument C (clause step) R (Succ B) T (Succ W) (slot EnvGet) [ext (Var 0) (Var 1);index step;output step] [E;j;u] 2 (exact_head step) (here _ _)) as HU;
 assert (VV:derives C (vars (up k A) (up k L) (up k i) (ext (Var 0) (Var 1)))) by
 (eapply ArithmeticFactTransport.transport;[|apply under;exact PV];split;[apply eq_reflexivity|split;[apply symmetry;exact HE|exact tt]]) end.
 cbn [nth] in HE,HU.
 eapply carry;[exact HU|].
 destruct step;cbn [clause index output] in *;unfold k in *;cbn [local_count] in *.
 - match goal with |-derives ?C _=>pose proof (recursive_premise C get_successor R (Succ B) T (Succ W) (query EnvGet [E;j;u])
   0 (slot EnvGet) [Var 0;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as GL end.
   eapply use_at;[eapply prior;[apply under;exact PP|eapply right_equality;[exact HE|apply ArithmeticBinaryConstructors.first_bound]]| |exact GL].
   eapply ArithmeticVariableEnvironmentImages.tail;[apply under;exact PM|exact VV].
 - eapply head;[apply under;exact PM|exact VV].
Defined.
Definition point_step G B W L R A T E i j u
 (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (P:derives G (before (property W L A T) E)) (V:derives G (vars A L i E)) (U:derives G (get T W E j u)):
 derives G (shape u).
Proof. eapply ArithmeticHereditaryFacts.cases;[|exact MT|exact U];split;[exact (branch_case G false B W L R A T E i j u MA P V)|split;[exact (branch_case G true B W L R A T E i j u MA P V)|exact tt]]. Defined.
Definition at_step G B W L R A T E
 (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W))) (P:derives G (before (property W L A T) E)):
 derives G (at_code W L A T E).
Proof.
 pose proof (push 3 (Add W L) G _ MA) as PM;unfold raise in PM;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PM.
 pose proof (push 3 (Add W L) G _ MT) as PT;unfold raise in PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
 pose proof (push 3 (Add W L) G _ P) as PP;unfold raise in PP;rewrite before_rename,property_ren in PP.
 apply introduce,imp_intro,imp_intro;eapply point_step;[relax PM|relax PT|relax PP|apply under,here|apply here].
Defined.
Definition all_entries G B W L R A T
 (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W))):derives G (All (property W L A T)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MA) as PM;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PM.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
 apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|apply under;exact PT|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun F=>derives C F) _ _ (past_property W L A T)) end;apply here.
Defined.
Definition lookup G B W L R A T E i j u
 (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (V:derives G (vars A L i E)) (U:derives G (get T W E j u)):derives G (shape u).
Proof. pose proof (all_elim _ _ E (all_entries G B W L R A T MA MT)) as H;rewrite property_inst in H;exact (use_at _ _ _ _ _ _ _ _ _ H V U). Defined.
End Listed.

Definition rigid G s v seed g x A (started:derives G (start s v))
 (current:derives G (ArithmeticFusedGradedLookup.state (target s) seed g (depth v) (context v)))
 (shape:derives G (ArithmeticWorkerBodyParallelHead.variable x)) (ty:derives G (typing (interpretation s) (depth v) (context v) x A)):
 derives G (valid (worlds s v) seed g (depth v) (context v) x A).
Proof.
 pose proof (push 1 x G _ started) as hh;unfold raise in hh;rewrite start_ren in hh.
 pose proof (push 1 x G _ current) as cc;unfold raise in cc;rewrite ArithmeticFusedGradedLookup.state_ren,target_ren in cc.
 pose proof (push 1 x G _ ty) as yy;unfold raise in yy;rewrite typing_rename,interp_ren in yy.
 eapply (eliminate 1 x);[|exact shape];unfold raise;rewrite V.validity_ren,ArithmeticFusedInsertionPaths.node_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren.
 pose (s':=move_setup Datatypes.S s);pose (v':=move_frame Datatypes.S v).
 eapply (ArithmeticFusedResidualVariable.move_root _ (worlds s' v') (up 1 seed) (up 1 g) (depth v') (context v') (var (Var 0)) (up 1 A));
 [apply eq_reflexivity|apply symmetry,here|apply eq_reflexivity|].
 eapply (ArithmeticFusedCapturedLeafPaths.variable _ s' v');[apply under;exact hh|apply under;eapply and_right;exact cc|].
 eapply ArithmeticFactTransport.transport;[|apply under;exact yy];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply here|split;[apply eq_reflexivity|exact tt]]]].
Defined.

Definition listed_slots G s v seed g L T d E (started:derives G (start s v))
 (current:derives G (ArithmeticFusedGradedLookup.state (target s) seed g (depth v) (context v)))
 (ma:derives G (ArithmeticVariableEnvironmentProgram.model L (syntax_table (K0 s)) (Succ (syntax_bound (K0 s))) T (Succ L)))
 (li:derives G (ArithmeticVariableEnvironmentProgram.fact T (Succ L) d E)):
 derives G (slots (K0 s) (interpretation s) (worlds s v) seed g (depth v) (context v) E).
Proof.
 pose (b:=box (K0 s) (interpretation s)).
 pose proof (push 3 b G _ started) as hh;unfold raise in hh;rewrite start_ren in hh.
 pose proof (push 3 b G _ current) as cc;unfold raise in cc;rewrite ArithmeticFusedGradedLookup.state_ren,target_ren in cc.
 pose proof (push 3 b G _ ma) as mm;unfold raise in mm;rewrite ArithmeticVariableEnvironmentProgram.model_rename in mm.
 pose proof (push 3 b G _ li) as ll;unfold raise in ll;rewrite ArithmeticVariableEnvironmentProgram.fact_rename in ll.
 pose (f:=fun i=>3+i);pose (s':=move_setup f s);pose (v':=move_frame f v).
 unfold slots;apply introduce,imp_intro,imp_intro.
 change (W.up0 3 (worlds s v)) with (W.ren f (worlds s v));rewrite ArithmeticFusedFutureGuardedFrame.worlds_ren.
 eapply (rigid _ s' v' (up 3 seed) (up 3 g));[do 2 apply under;exact hh|do 2 apply under;exact cc| |].
 - eapply (Listed.lookup _ (syntax_bound (K0 s')) (worker_bound (K0 s')) (up 3 L) (syntax_table (K0 s'))
     (up 3 T) (worker_table (K0 s')) (up 3 E) (up 3 d) (Var 2) (Var 1)).
   + do 2 apply under;exact mm.
   + do 2 apply under;exact (worker_model _ _ (ArithmeticFusedCapturedNumerics.worker_conditions _ s' v' hh)).
   + do 2 apply under;exact ll.
   + apply under,here.
 - unfold s';rewrite <-interp_ren;apply here.
Defined.

(** At the actual offset-identity capture site the consecutive-variable table
    exists for the exact mapped environment F, before closure packaging. *)
Definition initialization G s v seed g O I L P J m h n C E t T d D F
 (started:derives G (start s v)) (current:derives G (ArithmeticFusedGradedLookup.state (target s) seed g (depth v) (context v)))
 (captured:derives G (ArithmeticOffsetIdentityEnvironment.current O I (worker s) L P J m h n C E t T d D F)):
 derives G (slots (K0 s) (interpretation s) (worlds s v) seed g (depth v) (context v) F).
Proof.
 pose (p:=ArithmeticOffsetIdentityEntry.frame (worker s) L P J m h n E Zero Zero Zero).
 pose proof (and_left _ _ _ captured) as common.
 assert (ready:derives G (ArithmeticFusedFutureOffsetEntries.ready p)) by (field common).
 assert (origin0:derives G (ArithmeticFusedSpineDuplicate.identity_origin I (K0 s))) by (field common).
 pose proof (ArithmeticOffsetIdentityEnvironment.root_scope_normal G O I (worker s) L P J m h n C E t T common) as scope.
 assert (init:derives G (ArithmeticFusedFutureOffsetVariables.seed p)).
 { unfold ArithmeticFusedFutureOffsetVariables.seed;do 3 (apply and_intro;[first [field ready|field scope]|]).
   eapply (ArithmeticFusedSpineDuplicate.old_fact _ I (K0 s) ArithmeticHereditaryProgram.Identity);[exact origin0|].
   eapply ArithmeticIdentityReplaceOperations.source_fact;[field origin0|field common]. }
 assert (within:derives G (Le d (ArithmeticFusedFutureOffsetEntries.height p))) by (field captured).
 assert (mapped:derives G (ArithmeticOffsetEnvironmentBridge.output L d n n E F)) by (field captured).
 pose proof (renaming _ _ Datatypes.S started) as hh;rewrite start_ren in hh.
 pose proof (renaming _ _ Datatypes.S current) as cc;rewrite ArithmeticFusedGradedLookup.state_ren,target_ren in cc.
 pose proof (renaming _ _ Datatypes.S init) as ii;rewrite ArithmeticFusedFutureOffsetVariables.seed_ren in ii.
 pose proof (renaming _ _ Datatypes.S within) as bb.
 pose proof (renaming _ _ Datatypes.S mapped) as mm;rewrite ArithmeticOffsetEnvironmentBridge.output_rename in mm.
 pose (l:=ArithmeticFusedFutureOffsetVariables.limit p).
 eapply ex_elim;[exact (ArithmeticVariableEnvironmentProgram.exists_model G l (syntax_table (K0 s)) (Succ (syntax_bound (K0 s))) (Succ l))|].
 unfold shift_formula;rewrite slots_ren,interp_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren.
 pose (s':=move_setup Datatypes.S s);pose (v':=move_frame Datatypes.S v);pose (p':=ArithmeticFusedFutureOffsetEntries.ren Datatypes.S p).
 eapply (listed_slots _ s' v' (shift_term seed) (shift_term g) (shift_term l) (Var 0) (shift_term d) (shift_term F));
 [apply under;exact hh|apply under;exact cc|eapply and_right;apply here|].
 replace (shift_term l) with (ArithmeticFusedFutureOffsetVariables.limit p') by
   (unfold l,p';symmetry;apply ArithmeticFusedFutureOffsetVariables.limit_ren).
 eapply (ArithmeticFusedFutureOffsetVariables.at_depth _ p' (Var 0) (shift_term d) (shift_term F));
 [eapply ArithmeticFusedFutureOffsetVariables.assemble;[apply under;exact ii|]|apply under;exact bb|apply under;exact mm].
 unfold ArithmeticFusedFutureOffsetVariables.model,p';rewrite <-ArithmeticFusedFutureOffsetVariables.limit_ren.
 eapply and_right;apply here.
Defined.
Definition body G O s v P Q m q clock k C E u arg T X a B b r y V0 seed g
 (started:derives G (start s v)) (old:derives G (slots (K0 s) (interpretation s) (worlds s v) seed g (depth v) (context v) E))
 (argument:derives G (ArithmeticFusedResidualResult.point (local s v) (worlds s v) seed g arg T u X))
 (h:derives G (ArithmeticFusedCapturedMemory.answer_point O (K0 s) (interpretation s) P Q m q clock k C
   (depth v) (context v) (ext E u) (var a) B b r y V0)):
 derives G (valid (worlds s v) seed g (depth v) (context v) y V0).
Proof.
 eapply answer;[exact started| |exact h].
 eapply append;[exact (ArithmeticFusedCapturedNumerics.worker_conditions _ _ _ started)|
   exact (ArithmeticFusedFutureGuardedCompletion.target_model _ _ _ started)|exact old|
   field (and_left _ _ _ (and_left _ _ _ argument))|exact (and_right _ _ _ (and_right _ _ _ argument))].
Defined.
End ArithmeticFusedCapturedSlots.
Print Assumptions ArithmeticFusedCapturedSlots.initialization.
Print Assumptions ArithmeticFusedCapturedSlots.append.
Print Assumptions ArithmeticFusedCapturedSlots.answer.
Print Assumptions ArithmeticFusedCapturedSlots.body.
