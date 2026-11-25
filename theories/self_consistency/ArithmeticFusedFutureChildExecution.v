(** Run the supported proper child after selecting all its finite models.
    The only recursive input is the earlier subject row. The old joint
    environment, typing and target context come from the original tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticStructuralCallBounds ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticJointEnvironment ArithmeticJointEnvironmentTransfer ArithmeticJointApplicationAssembly ArithmeticFusedTerminalEnvironment
 ArithmeticOffsetEnvironmentSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticFixedOriginInterpretation ArithmeticOffsetContextData ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionOperations
 ArithmeticFusedZeroSelection ArithmeticFusedEnvironmentWidth ArithmeticFusedFutureMapChoice ArithmeticFusedFutureCompactChoice ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureFrameModels
 ArithmeticFusedFutureEnvironmentStep ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureRankOne ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureSupportedChild
 ArithmeticFusedFutureTyping ArithmeticFusedFutureSupportedPrior ArithmeticFusedWorkerRow ArithmeticFusedRankOneReplaySyntax.
Module ArithmeticFusedFutureChildExecution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module C:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module R:=ArithmeticFusedRankOneReplaySyntax.ArithmeticFusedRankOneReplaySyntax.
Module M:=ArithmeticFusedFutureMapChoice.ArithmeticFusedFutureMapChoice.
Module V:=ArithmeticFusedFutureObserverChoice.ArithmeticFusedFutureObserverChoice.
Module Y:=ArithmeticFusedFutureCompactChoice.ArithmeticFusedFutureCompactChoice.
Module F:=ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Module A:=ArithmeticFusedFutureFrameModels.ArithmeticFusedFutureFrameModels.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module S:=ArithmeticFusedZeroSelection.ArithmeticFusedZeroSelection.
Module E:=ArithmeticFusedTerminalEnvironment.ArithmeticFusedTerminalEnvironment.
Local Abbreviation cap:=ArithmeticFusedEnvironmentWidth.limit.
Local Abbreviation rn:=rename_term.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation src:=C.source.
Local Abbreviation tr:=C.transport.
Local Abbreviation env:=ArithmeticJointEnvironment.environment.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation wf:=ArithmeticFusedWorkerRow.wf.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Local Ltac piece H:=solve [field H].
Section Child.
Variables (G:list formula) (O K T:parameters) (W:C.parameters) (L:ArithmeticOffsetEnvironmentSetup.parameters) (Q0:Q.parameters) (J:parameters)
 (w h k D n X E0 z t A0 parent:term).
Let m:=M.visible w h.
Let B:=cap m.
Let P:=A.instance O W L Q0 J w h k D n X E0 z.
Variable old:derives G (A.start O K T w k D n X E0 z).
Variable setup:derives G (A.ready P w h B).
Variable small:derives G (And (Le z w) (And (Le X w) (And (Le t w) (Le A0 w)))).
Variable typed:derives G (ty O k D t A0).
Variable normal:derives G (ArithmeticHereditaryNormalSyntax.normal O k t).
Variable wellformed:derives G (wf T n X).
Definition run (parent_row:derives G (ArithmeticFusedFutureSupportedPrior.prior P B B parent)) (child:derives G (Le (Succ t) parent)):
 derives G (ArithmeticFusedFutureComputedEntry.result P B t A0).
Proof.
 assert (initial:derives G (F.initial P)) by (field setup). pose proof (and_left _ _ _ initial) as mods.
 assert (IN:derives G (ArithmeticFusedFutureTyping.interpretation Q0 J)) by (field mods).
 assert (ML:derives G (Y.funded L W w h)) by (field setup).
 assert (R0:derives G (Y.capacities L (src W) w h)) by (field ML).
 assert (CM:derives G (C.conditions W)) by (field ML).
 assert (CH:derives G (V.chosen O W Q0 J w m B h)) by (field setup).
 assert (CC:derives G (V.costs O W Q0 J w m B h)) by (field CH).
 assert (fixed:derives G (ArithmeticFusedFutureEnvironmentStep.fixed W L J m)) by (field mods).
 assert (MJ:derives G (conditions J)) by (field IN).
 assert (wm:derives G (Le w m)) by (unfold m,M.visible;S.pick).
 assert (mb:derives G (Le m B)) by apply ArithmeticAdditionCancellation.extend_right.
 assert (wb:derives G (Le w B)) by (eapply transitive;eassumption).
 assert (ss:derives G (ArithmeticFusedFutureRankOne.fixed (tr W) L Q0 O (src W) J m B k n t A0)).
 { unfold ArithmeticFusedFutureRankOne.fixed;repeat first [exact (C.transport_conditions _ _ CM)|piece fixed|exact IN|piece old|exact (C.source_syntax_include _ _ CM)|
   exact (ArithmeticWorkerConstructionOperations.source_worker_cover _ _ CM)|piece CC|piece mods|solve [eapply transitive with (t:=w);[field small|first [exact wm|exact wb]]]|apply and_intro]. }
 assert (prepare:derives G (ArithmeticFusedFutureSupportedChild.start P (tr W) B B t A0 parent)).
 { unfold ArithmeticFusedFutureSupportedChild.start,ArithmeticFusedFutureComputedEntry.resources,ArithmeticFusedWorkerRow.data;
   repeat first [exact initial|exact ss|exact typed|piece setup|exact normal|apply reflexive|exact child|exact parent_row|
     solve [eapply transitive;[|exact wb];field small]|apply and_intro]. }
 assert (old_fits:derives G (E.covers K J)).
 { unfold E.covers;repeat first [solve [eapply transitive with (t:=w);[field old|eapply transitive;[|field CC];field R0]]|apply and_intro]. }
 assert (ts:derives G (Le (syntax_bound T) (syntax_bound J))) by (eapply transitive with (t:=w);[field old|eapply transitive;[|field CC];field R0]).
 assert (tn:derives G (Le (normal_bound T) (normal_bound J))) by (eapply transitive with (t:=w);[field old|eapply transitive;[|field CC];field R0]).
 pose proof (E.environment _ O K J T z one k D n X E0 ltac:(field old) MJ old_fits ltac:(field old)) as JW.
 pose proof (ArithmeticJointEnvironmentTransfer.typing_export _ O J T J z one k D n X E0 ltac:(field old) MJ ts tn JW) as JE.
 pose proof (ArithmeticJointApplicationAssembly.normal_fact _ T J ArithmeticNormalizedProgram.Wf [n;X] ltac:(field old) MJ ts tn wellformed) as WF.
 assert (xs:derives G (Le X (ArithmeticFixedOriginInterpretation.seed Q0))).
 { eapply transitive with (t:=w);[field small|eapply transitive with (t:=Q.src_bound Q0);[field CC|eapply transitive;[exact (ArithmeticTypingOffsetModels.source_scope_bound _ _ ltac:(field IN))|apply ArithmeticAdditionCancellation.extend_right]]]. }
 assert (rh:derives G (Le (V.rep m B) (worker_bound J))) by (field CC).
 assert (th:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [m;ArithmeticFixedOriginInterpretation.seed Q0;B;B]) (normal_bound J))) by (field CC).
 assert (room:derives G (ArithmeticFusedWorkerRow.room J B one n X E0 t A0)).
 { unfold ArithmeticFusedWorkerRow.room.
   do 2 (apply and_intro;[eapply transitive;[|exact wb];field small|]).
   do 2 (apply and_intro;[eapply transitive;[|exact rh];unfold V.rep;apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|];
     do 5 (apply ArithmeticStructuralCallBounds.pair_monotone;[first [apply reflexive|eapply transitive;[|exact wm];first [field small|field old]]|]);apply reflexive|]).
   eapply transitive;[|exact th];apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
   do 4 (apply ArithmeticStructuralCallBounds.pair_monotone;[first [apply reflexive|exact xs|eapply transitive;[|exact wm];field old]|]);apply reflexive. }
 eapply (ArithmeticFusedFutureSupportedChild.construct G P (tr W) B B t A0 z parent);[exact prepare|field setup|unfold ArithmeticFusedWorkerRow.data;repeat first [solve [eapply transitive;[|exact wb];field small]|apply and_intro]|exact room|exact WF|exact JE].
Defined.
End Child.
End ArithmeticFusedFutureChildExecution.
Print Assumptions ArithmeticFusedFutureChildExecution.run.
