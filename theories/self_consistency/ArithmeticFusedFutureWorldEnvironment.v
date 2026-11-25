(** Construct the original joint rank-one environment at every target prefix.
    Each original image carries either its checked typing or a future typing
    obtained from the proper child. Intermediate worker calls need no typing. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticWitnessAssignments
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticScopeCarrier ArithmeticLookupScope ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedDestinationCarriers ArithmeticJointEnvironment ArithmeticWorkerConstructionSetup ArithmeticHereditaryNaturalitySetup
 ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax ArithmeticOffsetEnvironmentBridge ArithmeticOffsetEnvironmentCoherenceSyntax ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetSubstitutionWitnesses
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin ArithmeticFixedOriginOperations
 ArithmeticFusedRankOneReplaySyntax ArithmeticFusedFutureTyping ArithmeticFusedFutureSibling ArithmeticFusedFutureEnvironmentStep ArithmeticFusedFutureOffsetEntries ArithmeticFusedFutureOffsetNormals.
Module ArithmeticFusedFutureWorldEnvironment.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Record parameters:=Parameters {construction:ArithmeticWorkerConstructionSetup.parameters; maps:ArithmeticOffsetEnvironmentSetup.parameters; prefixes:ArithmeticTypingOffsetParameters.parameters;
 source:ArithmeticHereditaryNormalSetup.parameters; target:ArithmeticHereditaryNormalSetup.parameters; ceiling:term; width:term; arity:term; domain:term; depth:term; context:term; env:term}.
Definition action f P:=Parameters (ArithmeticWorkerConstructionSetup.map_parameters f (construction P)) (ArithmeticOffsetEnvironmentSetup.map_parameters f (maps P))
 (ArithmeticTypingOffsetParameters.map_parameters f (prefixes P)) (map_parameters f (source P)) (map_parameters f (target P)) (f (ceiling P)) (f (width P))
 (f (arity P)) (f (domain P)) (f (depth P)) (f (context P)) (f (env P)).
Definition ren f:=action (rename_term f).
Definition sub f:=action (subst_term f).
Definition lift a:=ren (fun x=>a+x).
Local Abbreviation one:=(Succ Zero).
Local Abbreviation K P:=(ArithmeticWorkerConstructionSetup.source (construction P)).
Local Abbreviation Q P:=(ArithmeticTypingOffsetParameters.substitutions (prefixes P)).
Local Abbreviation h P:=(ArithmeticTypingOffsetParameters.amount (prefixes P)).
Local Abbreviation cap P:=(ArithmeticOffsetSubstitutionSetup.offset_bound (Q P)).
Local Abbreviation fixed:=ArithmeticFusedFutureEnvironmentStep.fixed.
Local Abbreviation interp:=ArithmeticFusedFutureTyping.interpretation.
Local Abbreviation future:=ArithmeticFusedFutureTyping.all_prefixes.
Local Abbreviation world:=ArithmeticFusedFutureSibling.world.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation sc:=ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation Nenv:=ArithmeticHereditaryNormalSyntax.environment.
Local Abbreviation output:=ArithmeticOffsetEnvironmentBridge.output.
Local Abbreviation prefix P d X:=(world (prefixes P) (depth P) (context P) d X).
Local Abbreviation map_at P d F:=(output (maps P) d (depth P) (arity P) (env P) F).
Local Abbreviation getH0 P i u:=(ArithmeticTypedEnvironmentSyntax.get (K P) (env P) i u).
Local Abbreviation look P i A:=(lookup (source P) (domain P) i A).
Local Abbreviation Ctx P:=(ArithmeticCheckerFacts.fact (syntax_table (source P)) (Succ (syntax_bound (source P))) Context [arity P;domain P]).
Local Abbreviation head m:=(ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvGet [m;m;m]).
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in getH R].
Definition frame P i A u V:=ArithmeticFusedFutureOffsetEntries.Frame (construction P) (maps P) (Q P) (target P) (ceiling P) (h P)
 (depth P) (arity P) (env P) i A u V.
Definition models P:=let O:=source P in let J:=target P in let L:=maps P in let m:=ceiling P in
 And (fixed (construction P) L J m) (And (interp (prefixes P) J) (And (conditions O)
 (And (Le (ArithmeticOffsetSubstitutionSetup.raw_source_bound (Q P)) (syntax_bound J)) (And (Le (head m) (worker_bound (K P)))
 (And (Le (Add (depth P) (h P)) m) (And (Le (h P) (ArithmeticOffsetEnvironmentSetup.base_bound L)) (And (Le (h P) (ArithmeticOffsetSubstitutionSetup.source_bound (Q P)))
 (And (Le (ArithmeticOffsetEnvironmentSetup.map_bound L) m) (And (Le (arity P) m) (And (Le (syntax_bound O) m) (Le (ArithmeticScopeCarrier.scope_limit (syntax_bound O)) (syntax_bound J)))))))))))).
Definition initial P:=And (models P) (And (Ctx P) (And (ArithmeticOffsetEnvironmentSyntax.source_scoped (maps P) (depth P) (arity P) (env P)) (Nenv (K P) (depth P) (env P)))).
Definition value P i A u V:=And (getH0 P i u) (And (replaced (K P) one (depth P) (env P) A V) (And (Imp (lambda u) (classified (source P) one (arity P) (domain P) A))
 (And (sc (prefixes P) (depth P) u) (And (sc (prefixes P) (depth P) V) (future (prefixes P) (target P) (depth P) (context P) u V))))).
Definition witness P i A:=exists_block 2 (width P) (value (lift 2 P) (up 2 i) (up 2 A) (Var 1) (Var 0)).
Definition point P i A:=Imp (Le (Succ i) (arity P)) (Imp (look P i A) (witness P i A)).
Definition entries P:=alls 2 (syntax_bound (source P)) (point (lift 2 P) (Var 1) (Var 0)).
Definition dest P d X F i A:=ArithmeticJointEnvironment.witness (source P) (target P) (target P) (cap P) one (arity P) (domain P) (Add (depth P) d) X F i A.
Definition goal P d X F:=ArithmeticJointEnvironment.environment (source P) (target P) (target P) (cap P) one (arity P) (domain P) (Add (depth P) d) X F.
Lemma action_compose P f g:action f (action g P)=action (fun t=>f (g t)) P.
Proof. destruct P;unfold action;cbn [construction maps prefixes source target ceiling width arity domain depth context env];rewrite ArithmeticWorkerConstructionSetup.map_parameters_compose,ArithmeticOffsetEnvironmentSetup.map_parameters_compose,ArithmeticTypingOffsetParameters.map_parameters_compose,!map_parameters_compose;reflexivity. Qed.
Lemma action_ext P f g (H:forall t,f t=g t):action f P=action g P.
Proof. unfold action;f_equal;first [apply ArithmeticWorkerConstructionSetup.map_parameters_ext,H|apply ArithmeticOffsetEnvironmentSetup.map_parameters_ext,H|apply ArithmeticTypingOffsetParameters.map_parameters_ext,H|apply map_parameters_ext,H|apply H]. Qed.
Lemma identity P:action (fun t=>t) P=P.
Proof. destruct P;unfold action;cbn [construction maps prefixes source target ceiling width arity domain depth context env];rewrite ArithmeticWorkerConstructionSetup.map_parameters_identity,ArithmeticOffsetEnvironmentSetup.map_parameters_identity,ArithmeticTypingOffsetParameters.map_parameters_identity,!map_parameters_identity;reflexivity. Qed.
Lemma lift_ren a P f:ren (ArithmeticClauseRenaming.lift_many a f) (lift a P)=lift a (ren f P).
Proof. unfold lift,ren;rewrite !action_compose;apply action_ext;intro t;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma lift_sub a P f:sub (ArithmeticGroundHornSyntax.lifts a f) (lift a P)=lift a (sub f P).
Proof. unfold lift,ren,sub;rewrite !action_compose;apply action_ext;intro t;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma assign_params P a f:sub (ArithmeticLocalAssignments.assign a f) (lift a P)=P.
Proof. unfold lift,sub,ren;rewrite action_compose;transitivity (action (fun x=>x) P);[apply action_ext;intro t;apply ArithmeticLocalAssignments.assign_up|apply identity]. Qed.
Lemma models_ren P f:rename_formula f (models P)=models (ren f P).
Proof. unfold models,interp,fixed,head,ArithmeticHereditaryProgram.query;cbn [rename_formula rename_term];rewrite ArithmeticWorkerConstructionSetup.conditions_rename,ArithmeticOffsetEnvironmentSetup.conditions_rename,ArithmeticOffsetEnvironmentCoherenceSyntax.cover_rename,ArithmeticFusedRankOneReplaySyntax.room_ren,ArithmeticTypingOffsetSetup.conditions_rename,!conditions_rename,ArithmeticCallSyntax.invoke_rename,ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Lemma initial_ren P f:rename_formula f (initial P)=initial (ren f P).
Proof. unfold initial;cbn [rename_formula];rewrite models_ren,ArithmeticCheckerFacts.fact_rename,ArithmeticOffsetEnvironmentSyntax.source_scoped_rename,ArithmeticHereditaryNormalSyntax.environment_rename;reflexivity. Qed.
Lemma value_ren P i A u V f:rename_formula f (value P i A u V)=value (ren f P) (rename_term f i) (rename_term f A) (rename_term f u) (rename_term f V).
Proof. unfold value;cbn [rename_formula];rewrite get_rename,replaced_rename,lambda_rename,classified_rename,!ArithmeticTypingOffsetOrigin.type_scope_rename,ArithmeticFusedFutureTyping.all_ren;reflexivity. Qed.
Lemma value_sub P i A u V f:subst_formula f (value P i A u V)=value (sub f P) (subst_term f i) (subst_term f A) (subst_term f u) (subst_term f V).
Proof. unfold value,sc;cbn [subst_formula];rewrite get_subst,replaced_subst,lambda_subst,classified_subst,!ArithmeticCheckerFacts.fact_subst,ArithmeticFusedFutureTyping.all_sub;reflexivity. Qed.
Lemma witness_ren P i A f:rename_formula f (witness P i A)=witness (ren f P) (rename_term f i) (rename_term f A).
Proof. unfold witness;rewrite ArithmeticBoundedClauseSyntax.block_rename,value_ren,lift_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma witness_sub P i A f:subst_formula f (witness P i A)=witness (sub f P) (subst_term f i) (subst_term f A).
Proof. unfold witness;rewrite ArithmeticGroundHornSyntax.block_subst,value_sub,lift_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma point_ren P i A f:rename_formula f (point P i A)=point (ren f P) (rename_term f i) (rename_term f A).
Proof. unfold point;cbn [rename_formula];rewrite lookup_rename,witness_ren;reflexivity. Qed.
Lemma point_sub P i A f:subst_formula f (point P i A)=point (sub f P) (subst_term f i) (subst_term f A).
Proof. unfold point;cbn [subst_formula];rewrite lookup_subst,witness_sub;reflexivity. Qed.
Lemma entries_ren P f:rename_formula f (entries P)=entries (ren f P).
Proof. unfold entries;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,lift_ren;reflexivity. Qed.
Lemma dest_ren P d X F i A g:rename_formula g (dest P d X F i A)=dest (ren g P) (rename_term g d) (rename_term g X) (rename_term g F) (rename_term g i) (rename_term g A).
Proof. unfold dest;rewrite ArithmeticJointEnvironment.witness_rename;reflexivity. Qed.
Definition start_component G P i A u V (M:derives G (initial P)) (HL:derives G (look P i A)) (E:derives G (value P i A u V)):derives G (ArithmeticFusedFutureOffsetEntries.beginning (frame P i A u V)).
Proof. pose proof (and_left _ _ _ M) as R. pose proof (and_right _ _ _ M) as S.
 assert (IN:derives G (interp (prefixes P) (target P))) by (getH R). assert (O:derives G (conditions (source P))) by (getH R).
 assert (J:derives G (conditions (target P))) by (getH IN).
 assert (P0:derives G (ArithmeticTypingOffsetSetup.conditions (prefixes P))) by (getH IN).
 assert (ST:derives G (ArithmeticCheckerFacts.fact (syntax_table (target P)) (Succ (syntax_bound (target P))) Scope [arity P;A])) by
 (eapply ArithmeticLookupScope.scope_lookup;[getH R|exact (original_model _ _ O)|exact (original_model _ _ J)|getH S|exact HL]).
 assert (field:forall j, derives G (Le (nth j [domain P;i;A] Zero) (ceiling P))) by (intro j;eapply transitive with (t:=syntax_bound (source P));[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [domain P;i;A] j HL)|getH R]).
 unfold ArithmeticFusedFutureOffsetEntries.beginning;apply and_intro.
 - unfold ArithmeticFusedFutureOffsetEntries.ready;apply and_intro;[getH R|apply and_intro;[exact (ArithmeticTypingOffsetModels.substitution_conditions _ _ P0)|]].
   do 7 (apply and_intro;[getH R|]);apply and_intro;[exact (field 2)|exact (field 1)].
 - do 6 (apply and_intro;[first [exact ST|getH S|getH E]|]);getH E.
Defined.
Definition at_offsets G P d X F i A u V v Y (M:derives G (initial P)) (W:derives G (prefix P d X)) (E:derives G (map_at P d F))
 (L:derives G (look P i A)) (B:derives G (value P i A u V)) (U:derives G (off (prefixes P) Zero d u v)) (C:derives G (off (prefixes P) Zero d V Y)):
 derives G (dest P d X F i A).
Proof. pose (p:=frame P i A u V).
 pose proof (ArithmeticFusedFutureOffsetEntries.at_depth _ p d F v Y (start_component _ P i A u V M L B) ltac:(getH W) ltac:(apply and_intro;[exact E|apply and_intro;assumption])) as OUT.
 pose proof (and_left _ _ _ M) as R. pose proof (and_left _ _ _ R) as AC. assert (JR:derives G (ArithmeticFusedRankOneReplaySyntax.room (target P) (K P) (ceiling P))) by (getH AC).
 assert (J:derives G (conditions (target P))) by (getH JR). assert (MK:derives G (conditions (K P))) by (getH JR).
 eapply (ArithmeticJointEnvironment.witness_intro _ (source P) (target P) (target P) (cap P) one (arity P) (domain P) (Add (depth P) d) X F i A v Y).
 - exact (ArithmeticOffsetSubstitutionSyntax.field _ (Q P) Zero d u v 3 U).
 - exact (ArithmeticOffsetSubstitutionSyntax.field _ (Q P) Zero d V Y 3 C).
 - eapply (ArithmeticTypedDestinationCarriers.worker _ (K P) (target P) ArithmeticHereditaryProgram.EnvGet);[exact MK|exact J|getH JR|getH JR|getH OUT].
 - eapply (ArithmeticTypedDestinationCarriers.worker _ (K P) (target P) ArithmeticHereditaryProgram.Replace);[exact MK|exact J|getH JR|getH JR|getH OUT].
 - eapply (ArithmeticFusedFutureTyping.use _ (prefixes P) (target P) (depth P) (context P) u V d X v Y);[|getH W|getH W|getH W].
   unfold ArithmeticFusedFutureTyping.support;do 4 (apply and_intro;[first [exact U|exact C|getH B]|]);getH B.
 - apply imp_intro;eapply imp_elim;[apply under;getH B|eapply imp_elim;[apply under;getH OUT|apply here]].
Defined.
Definition after_image G P d X F i A u V v (M:derives G (initial P)) (W:derives G (prefix P d X)) (E:derives G (map_at P d F))
 (L:derives G (look P i A)) (B:derives G (value P i A u V)) (U:derives G (off (prefixes P) Zero d u v)):derives G (dest P d X F i A).
Proof. pose proof (and_left _ _ _ M) as R. assert (IN:derives G (interp (prefixes P) (target P))) by (getH R).
 pose proof (renaming _ _ Datatypes.S M) as PM;rewrite initial_ren in PM. pose proof (renaming _ _ Datatypes.S W) as PW;rewrite ArithmeticFusedFutureSibling.world_ren in PW.
 pose proof (renaming _ _ Datatypes.S E) as PE;rewrite ArithmeticOffsetEnvironmentBridge.output_rename in PE.
 pose proof (renaming _ _ Datatypes.S L) as PL;rewrite lookup_rename in PL. pose proof (renaming _ _ Datatypes.S B) as PB;rewrite value_ren in PB.
 pose proof (renaming _ _ Datatypes.S U) as PU;rewrite ArithmeticTypingOffsetOrigin.offset_rename in PU.
 eapply ex_elim;[exact (ArithmeticOffsetSubstitutionWitnesses.construct_one G (Q P) (depth P) Zero d V (ArithmeticTypingOffsetModels.substitution_conditions _ (prefixes P) ltac:(getH IN)) (transitive G d (h P) (ArithmeticOffsetSubstitutionSetup.source_bound (Q P)) ltac:(getH W) ltac:(getH R)) (zero _ _) ltac:(getH B))|].
 unfold shift_formula;rewrite dest_ren. eapply (at_offsets _ (ren Datatypes.S P) (shift_term d) (shift_term X) (shift_term F) (shift_term i) (shift_term A) (shift_term u) (shift_term V) (shift_term v) (Var 0));
 [apply under;exact PM|apply under;exact PW|apply under;exact PE|apply under;exact PL|apply under;exact PB|apply under;exact PU|eapply and_right;apply here].
Defined.
Definition from_value G P d X F i A u V (M:derives G (initial P)) (W:derives G (prefix P d X)) (E:derives G (map_at P d F))
 (L:derives G (look P i A)) (B:derives G (value P i A u V)):derives G (dest P d X F i A).
Proof. pose proof (and_left _ _ _ M) as R. assert (IN:derives G (interp (prefixes P) (target P))) by (getH R).
 pose proof (renaming _ _ Datatypes.S M) as PM;rewrite initial_ren in PM. pose proof (renaming _ _ Datatypes.S W) as PW;rewrite ArithmeticFusedFutureSibling.world_ren in PW.
 pose proof (renaming _ _ Datatypes.S E) as PE;rewrite ArithmeticOffsetEnvironmentBridge.output_rename in PE.
 pose proof (renaming _ _ Datatypes.S L) as PL;rewrite lookup_rename in PL. pose proof (renaming _ _ Datatypes.S B) as PB;rewrite value_ren in PB.
 eapply ex_elim;[exact (ArithmeticOffsetSubstitutionWitnesses.construct_one G (Q P) (depth P) Zero d u (ArithmeticTypingOffsetModels.substitution_conditions _ (prefixes P) ltac:(getH IN)) (transitive G d (h P) (ArithmeticOffsetSubstitutionSetup.source_bound (Q P)) ltac:(getH W) ltac:(getH R)) (zero _ _) ltac:(getH B))|].
 unfold shift_formula;rewrite dest_ren. eapply (after_image _ (ren Datatypes.S P) (shift_term d) (shift_term X) (shift_term F) (shift_term i) (shift_term A) (shift_term u) (shift_term V) (Var 0));
 [apply under;exact PM|apply under;exact PW|apply under;exact PE|apply under;exact PL|apply under;exact PB|eapply and_right;apply here].
Defined.
Definition accepted G P i A (I:derives G (entries P)) (BI:derives G (Le (Succ i) (arity P))) (L:derives G (look P i A)):derives G (witness P i A).
Proof. pose (f:=fun j=>match j with 0=>A|_=>i end).
 assert (F:forall j,j<2->derives G (Le (f j) (syntax_bound (source P)))) by
 (intros [|[|j]] Hj;cbn [f];try lia;apply ArithmeticDiscreteOrder.reflects;[exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [domain P;i;A] 2 L)|exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [domain P;i;A] 1 L)]).
 pose proof (ArithmeticUniversalBlocks.assigned 2 _ _ _ _ F I) as H;rewrite point_sub,assign_params in H;exact (imp_elim _ _ _ (imp_elim _ _ _ H BI) L).
Defined.
Definition entry G P d X F i A (M:derives G (initial P)) (W:derives G (prefix P d X)) (E:derives G (map_at P d F)) (I:derives G (entries P))
 (BI:derives G (Le (Succ i) (arity P))) (L:derives G (look P i A)):derives G (dest P d X F i A).
Proof. pose (b:=width P). pose proof (push 2 b G _ M) as PM;unfold raise in PM;rewrite initial_ren in PM.
 pose proof (push 2 b G _ W) as PW;unfold raise in PW;rewrite ArithmeticFusedFutureSibling.world_ren in PW.
 pose proof (push 2 b G _ E) as PE;unfold raise in PE;rewrite ArithmeticOffsetEnvironmentBridge.output_rename in PE.
 pose proof (push 2 b G _ L) as PL;unfold raise in PL;rewrite lookup_rename in PL.
 eapply (eliminate 2 b);[|exact (accepted _ P i A I BI L)];unfold raise;rewrite dest_ren.
 eapply (from_value _ (lift 2 P) (up 2 d) (up 2 X) (up 2 F) (up 2 i) (up 2 A) (Var 1) (Var 0));
 [apply under;exact PM|apply under;exact PW|apply under;exact PE|apply under;exact PL|apply here].
Defined.
Definition at_world G P d X F (M:derives G (initial P)) (W:derives G (prefix P d X)) (E:derives G (map_at P d F)) (I:derives G (entries P)):
 derives G (goal P d X F).
Proof. pose (p:=frame P Zero Zero Zero Zero). pose proof (and_left _ _ _ M) as R. pose proof (and_left _ _ _ R) as AC.
 assert (JR:derives G (ArithmeticFusedRankOneReplaySyntax.room (target P) (K P) (ceiling P))) by (getH AC).
 assert (J:derives G (conditions (target P))) by (getH JR). assert (MK:derives G (conditions (K P))) by (getH JR).
 assert (A:derives G (ArithmeticFusedFutureOffsetNormals.start p)) by (apply and_intro;[exact AC|apply and_intro;[getH R|apply and_intro;getH M]]).
 pose proof (ArithmeticFusedFutureOffsetNormals.at_depth _ p d F A ltac:(getH W) E) as B.
 unfold goal,ArithmeticJointEnvironment.environment;apply and_intro.
 - eapply (ArithmeticTypedDestinationCarriers.worker _ (K P) (target P) ArithmeticHereditaryProgram.EnvScope);[exact MK|exact J|getH JR|getH JR|getH B].
 - apply and_intro.
   + eapply ArithmeticTypedDestinationCarriers.normal_environment;[exact MK|exact J|getH JR|getH AC|getH AC|getH B].
   + pose (b:=syntax_bound (source P)). pose proof (push 2 b G _ M) as PM;unfold raise in PM;rewrite initial_ren in PM.
     pose proof (push 2 b G _ W) as PW;unfold raise in PW;rewrite ArithmeticFusedFutureSibling.world_ren in PW.
     pose proof (push 2 b G _ E) as PE;unfold raise in PE;rewrite ArithmeticOffsetEnvironmentBridge.output_rename in PE.
     pose proof (push 2 b G _ I) as PI;unfold raise in PI;rewrite entries_ren in PI.
     apply introduce,imp_intro,imp_intro;eapply (entry _ (lift 2 P) (up 2 d) (up 2 X) (up 2 F) (Var 1) (Var 0));
     [apply under,under;exact PM|apply under,under;exact PW|apply under,under;exact PE|apply under,under;exact PI|apply under,here|apply here].
Defined.
Definition introduce_value G P i A u V (BU:derives G (Le u (width P))) (BV:derives G (Le V (width P)))
 (B:derives G (value P i A u V)):derives G (witness P i A).
Proof. unfold witness;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun j=>match j with 0=>V|_=>u end));[intros [|[|j]] Hj;cbn;try lia;assumption|].
 rewrite value_sub,assign_params,!ArithmeticLocalAssignments.assign_up;exact B. Defined.
Definition computed G P i A u V (B:derives G (ArithmeticJointEnvironment.value (source P) (K P) (target P) one (arity P) (domain P) (depth P) (context P) (env P) i A u V))
 (U:derives G (sc (prefixes P) (depth P) u)) (C:derives G (sc (prefixes P) (depth P) V))
 (T:derives G (future (prefixes P) (target P) (depth P) (context P) u V)):derives G (value P i A u V).
Proof. unfold value;do 5 (apply and_intro;[first [exact U|exact C|getH B]|]);exact T. Defined.
Definition original G P i A u V (M:derives G (interp (prefixes P) (target P)))
 (B:derives G (ArithmeticJointEnvironment.value (source P) (K P) (target P) one (arity P) (domain P) (depth P) (context P) (env P) i A u V))
 (T:derives G (ArithmeticTypingOffsetOrigin.origin (prefixes P) (depth P) (context P) u V)):derives G (value P i A u V).
Proof. pose proof (ArithmeticFusedFutureTyping.initial _ (prefixes P) (target P) (depth P) (context P) u V M T) as H.
 eapply computed;[exact B|getH H|getH H|getH H]. Defined.
End ArithmeticFusedFutureWorldEnvironment.
Print Assumptions ArithmeticFusedFutureWorldEnvironment.original.
Print Assumptions ArithmeticFusedFutureWorldEnvironment.computed.
Print Assumptions ArithmeticFusedFutureWorldEnvironment.at_world.
