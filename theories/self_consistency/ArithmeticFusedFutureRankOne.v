(** Keep a genuine child's Typing in the final observer and replay only both
    rank-one operations into the compact comparison observer. Original
    source typing supplies subject/classifier scope in the large table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionOrder ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalCallBounds ArithmeticScopeCarrier ArithmeticTypingScopes
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryCarrier ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedReplacementSyntax ArithmeticJointEnvironment ArithmeticHereditaryNaturalitySetup ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypedOffsetPrefix ArithmeticFixedOriginInterpretation
 ArithmeticFusedFutureTyping ArithmeticFusedFutureSibling ArithmeticFusedFuturePopulation ArithmeticFusedFutureContexts ArithmeticFusedWorkerRow
 ArithmeticFusedRankOneReplaySyntax ArithmeticFusedRankOneReentry ArithmeticRelativeModelCarrier ArithmeticStructuralCallBounds ArithmeticCallBounds ArithmeticCallSyntax.
Module ArithmeticFusedFutureRankOne.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation kr:=ArithmeticHereditaryNaturalitySetup.rename_parameters.
Local Abbreviation ku:=ArithmeticHereditaryNaturalitySetup.up_parameters.
Local Abbreviation kw:=ArithmeticHereditaryNaturalitySetup.worker_bound.
Local Abbreviation ks:=ArithmeticHereditaryNaturalitySetup.syntax_bound.
Local Abbreviation kt:=ArithmeticHereditaryNaturalitySetup.worker_table.
Local Abbreviation kwf:=ArithmeticHereditaryNaturalitySetup.conditions.
Local Abbreviation lr:=ArithmeticOffsetEnvironmentSetup.rename_parameters.
Local Abbreviation eb:=ArithmeticOffsetEnvironmentSetup.map_bound.
Local Abbreviation pr:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation h:=ArithmeticTypingOffsetParameters.amount.
Local Abbreviation seed:=ArithmeticFixedOriginInterpretation.seed.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation scope J k t:=(ArithmeticCheckerFacts.fact (syntax_table J) (Succ (syntax_bound J)) Scope [k;t]).
Local Abbreviation inputs:=ArithmeticFusedRankOneReplaySyntax.room.
Local Abbreviation result:=ArithmeticTypedReplacementSyntax.result.
Local Abbreviation pair:=ArithmeticTypedReplacementSyntax.point.
Local Abbreviation world:=ArithmeticFusedFutureSibling.world.
Local Abbreviation mapenv:=ArithmeticOffsetEnvironmentSyntax.mapped.
Local Abbreviation packet:=ArithmeticFusedFutureSibling.packet.
Local Abbreviation env:=ArithmeticJointEnvironment.environment.
Local Abbreviation row:=ArithmeticFusedWorkerRow.row.
Local Abbreviation child:=ArithmeticFusedWorkerRow.point.
Local Abbreviation room:=ArithmeticFusedWorkerRow.room.
Local Abbreviation data:=ArithmeticFusedWorkerRow.data.
Local Abbreviation interp:=ArithmeticFusedFutureTyping.interpretation.
Local Abbreviation wf:=ArithmeticFusedWorkerRow.wf.
Local Abbreviation op:=ArithmeticHereditaryProgram.query.
Local Abbreviation aux:=ArithmeticNormalizedProgram.query.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition replay K W J m n k F t A:=And (kwf K) (And (inputs J W m) (And (Le (syntax_bound W) (ks K)) (And (Le (worker_bound W) (kw K))
 (And (Le n m) (And (Le k m) (And (Le F m) (And (Le t m) (And (Le A m) (And (scope J k t) (scope J k A)))))))))).
Lemma replay_ren K W J m n k F t A g:rename_formula g (replay K W J m n k F t A)=replay (kr g K) (rename_parameters g W) (rename_parameters g J) (rename_term g m) (rename_term g n)
 (rename_term g k) (rename_term g F) (rename_term g t) (rename_term g A).
Proof. unfold replay;cbn [rename_formula];rewrite ArithmeticHereditaryNaturalitySetup.conditions_rename,ArithmeticFusedRankOneReplaySyntax.room_ren,!ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Definition observed G K W O J m n k C F D t A x Y L (H:derives G (replay K W J m n k F t A)) (E:derives G (env O J J L one k C n D F))
 (R:derives G (pair O J (worker_bound J) (worker_table J) one k C n D F t A x Y)):derives G (pair O J (kw K) (kt K) one k C n D F t A x Y).
Proof.
 assert (M:derives G (inputs J W m)) by (get H).
 assert (MW:derives G (conditions W)) by (get M). assert (MK:derives G (kwf K)) by (get H).
 assert (act:forall a v,derives G (Le a m)->derives G (scope J k a)->derives G (replaced J one n F a v)->
 derives G (ArithmeticTypedReplacementSyntax.target (kw K) (kt K) one n F a v)).
 { intros a v b s z;eapply (ArithmeticHereditaryCarrier.two_model_fact G (worker_bound W) (kw K) (syntax_bound W) (ks K) (syntax_table W) (ArithmeticHereditaryNaturalitySetup.syntax_table K)
  (worker_table W) (kt K) ArithmeticHereditaryProgram.Replace [one;n;F;a;v]);
  [get H|get H|exact (original_model _ W MW)|exact (ArithmeticHereditaryNaturalitySetup.original_model _ K MK)|exact (worker_model _ W MW)|exact (ArithmeticHereditaryNaturalitySetup.worker_model _ K MK)|
  eapply (ArithmeticFusedRankOneReentry.recover _ J W m n k F a v);[exact M|get H|get H|get H|exact b|get E|get E|exact s|exact z]]. }
 apply and_intro;[eapply act;[get H|get H|get R]|apply and_intro;[eapply act;[get H|get H|get R]|do 2 eapply and_right;exact R]]. Defined.
Definition compact G K W O J m n k C F D t A B L (H:derives G (replay K W J m n k F t A)) (E:derives G (env O J J L one k C n D F))
 (R:derives G (result O J B (worker_bound J) (worker_table J) one k C n D F t A)):derives G (result O J B (kw K) (kt K) one k C n D F t A).
Proof. pose proof (push 2 B G _ H) as PH;unfold raise in PH;rewrite replay_ren in PH.
 pose proof (push 2 B G _ E) as PE;unfold raise in PE;rewrite ArithmeticJointEnvironment.environment_rename in PE.
 unfold result in *;eapply (ArithmeticBoundedBlockMapping.map_block 2 B);[|exact R].
 eapply (observed _ (ku 2 K) (up_parameters 2 W) (up_parameters 2 O) (up_parameters 2 J) (up 2 m) (up 2 n) (up 2 k) (up 2 C) (up 2 F) (up 2 D) (up 2 t) (up 2 A) (Var 1) (Var 0) (up 2 L));[apply under;exact PH|apply under;exact PE|apply here].
Defined.
Definition put G K L O J B k C n E t A d X F (M:derives G (mapenv L d E F)) (R:derives G (result O J B (kw K) (kt K) one k C (Add n d) X F t A)):
 derives G (packet K L O J B one k C n E t A d X).
Proof. apply (ex_intro _ _ F);unfold inst;cbn [subst_formula subst_term replace_zero].
 rewrite ArithmeticOffsetEnvironmentSyntax.mapped_subst,ArithmeticTypedReplacementSyntax.result_subst,ArithmeticOffsetEnvironmentSetup.parameters_inst,!parameters_inst;cbn [subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ [d;E;F] 2 M)|apply and_intro;assumption]. Defined.
Definition fixed K L P O W J m B k n t A:=let vis:=Add (normal_bound O) (syntax_bound O) in let depth:=Add n (h P) in
 And (kwf K) (And (inputs J W m) (And (interp P J) (And (conditions O) (And (Le (syntax_bound W) (ks K)) (And (Le (worker_bound W) (kw K))
 (And (Le (ArithmeticScopeCarrier.scope_limit vis) (syntax_bound J)) (And (Le (ArithmeticNormalCallBounds.both_head vis vis) (normal_bound J))
 (And (Le depth m) (And (Le k m) (And (Le (eb L) m) (And (Le t m) (And (Le A m) (And (Le t B) (And (Le A B)
 (And (Le (op ArithmeticHereditaryProgram.Replace [one;m;m;m;B]) (worker_bound J))
 (Le (aux ArithmeticNormalizedProgram.Typing [m;seed P;B;B]) (normal_bound J))))))))))))))))).
Definition actual G K L P O W J m B I L0 k C n D E t A d X F
 (M:derives G (fixed K L P O W J m B k n t A)) (HP:derives G (typing O k C t A)) (HN:derives G (ArithmeticHereditaryNormalSyntax.normal O k t))
 (X0:derives G (world P n D d X)) (F0:derives G (mapenv L d E F)) (HE:derives G (env O J J L0 one k C (Add n d) X F))
 (D0:derives G (data I t A L0)) (IH:derives G (child O J I B one k C (Add n d) X F t A L0)):derives G (packet K L O J B one k C n E t A d X).
Proof.
 assert (MO:derives G (conditions O)) by (get M). assert (IP:derives G (interp P J)) by (get M).
 assert (MJ:derives G (conditions J)) by (get IP). assert (MP:derives G (ArithmeticTypingOffsetSetup.conditions P)) by (get IP).
 assert (Z:derives G (ArithmeticTypedOffsetPrefix.state P n D d X)) by (get X0).
 assert (WF:derives G (wf J (Add n d) X)).
 { eapply (ArithmeticRelativeModelCarrier.two_model_fact _ _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.Wf [Add n d;X]);
 [get IP|get IP|exact (ArithmeticTypingOffsetModels.target_original _ P MP)|exact (original_model _ J MJ)|exact (ArithmeticTypingOffsetSetup.target_auxiliary _ P MP)|exact (normal_model _ J MJ)|get Z]. }
 pose proof (ArithmeticTypingScopes.typing_scopes G (normal_bound O) (syntax_bound O) (syntax_bound J) (normal_bound J) (syntax_table O) (syntax_table J) (normal_table O) (normal_table J) k C t A
 ltac:(get M) ltac:(get M) (original_model _ O MO) (original_model _ J MJ) (normal_model _ O MO) (normal_model _ J MJ) HP) as SC.
 assert (DEP:derives G (Le (Add n d) m)) by (eapply transitive with (t:=Add n (h P));[apply ArithmeticAdditionOrder.right_monotone;get X0|get M]).
 assert (EF:derives G (Le F m)) by (eapply transitive with (t:=eb L);[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ [d;E;F] 2 F0)|get M]).
 assert (small:derives G (replay K W J m (Add n d) k F t A)) by (unfold replay;do 10 (apply and_intro;[first [exact DEP|exact EF|get M|get SC]|]);get SC).
 assert (R:derives G (room J B one (Add n d) X F t A)).
 { assert (head:forall v,derives G (Le v m)->derives G (Le (op ArithmeticHereditaryProgram.Replace [one;Add n d;F;v;B]) (worker_bound J))).
   { intros v BV;eapply transitive with (t:=op ArithmeticHereditaryProgram.Replace [one;m;m;m;B]);[|get M];unfold op,invoke;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. }
   unfold room;do 2 (apply and_intro;[get M|]);do 2 (apply and_intro;[apply head;get M|]).
   eapply transitive with (t:=aux ArithmeticNormalizedProgram.Typing [m;seed P;B;B]);[|get M];unfold aux,invoke;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone|get X0]. }
 eapply (put _ K L O J B k C n E t A d X F);[exact F0|].
 eapply (compact _ K W O J m _ _ _ _ _ _ _ _ L0);[exact small|exact HE|].
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ IH D0) R) HP) HN) WF) HE).
Defined.
End ArithmeticFusedFutureRankOne.
Print Assumptions ArithmeticFusedFutureRankOne.compact.
Print Assumptions ArithmeticFusedFutureRankOne.actual.
