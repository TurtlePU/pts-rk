(** At the first binder, initialize the original two anchored prefixes and
    lift the ordinary environment with the domain computed by the proper
    rank-one child. The source typing and target Wf may come from different
    finite tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticRelativeModelCarrier ArithmeticModelCarrier ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticJointEnvironment ArithmeticFusedTerminalEnvironment ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticWorkerConstructionSetup ArithmeticOffsetEnvironmentSetup
 ArithmeticJointFrameSyntax ArithmeticJointFrameInitial ArithmeticJointWorkerStorage ArithmeticSupportedEnvironmentInitial ArithmeticSupportedEnvironmentSyntax ArithmeticFusedWorkerRow
 ArithmeticFusedZeroSelection ArithmeticFusedZeroInitialFrame ArithmeticFusedFutureWorldEnvironment ArithmeticFusedEnvironmentWidth ArithmeticFusedFutureMapChoice ArithmeticFusedFutureCompactChoice
 ArithmeticFusedFutureSourceReserve ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureFrameModels ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureAnchoredBinder ArithmeticFusedFutureBinderActions ArithmeticFusedFutureChildExecution ArithmeticFusedFutureSupportedPrior ArithmeticFusedZeroFrameWitnesses ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning.
Module ArithmeticFusedFutureFirstBinder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module C:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module P:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module Y:=ArithmeticFusedFutureCompactChoice.ArithmeticFusedFutureCompactChoice.
Module V:=ArithmeticFusedFutureObserverChoice.ArithmeticFusedFutureObserverChoice.
Module B:=ArithmeticFusedFutureBinderChoice.ArithmeticFusedFutureBinderChoice.
Module F:=ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Module A:=ArithmeticFusedFutureFrameModels.ArithmeticFusedFutureFrameModels.
Module E:=ArithmeticFusedTerminalEnvironment.ArithmeticFusedTerminalEnvironment.
Module J:=ArithmeticJointFrameSyntax.ArithmeticJointFrameSyntax.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation src:=C.source.
Local Abbreviation wf:=ArithmeticFusedWorkerRow.wf.
Local Abbreviation env:=ArithmeticJointEnvironment.environment.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation startlog:=ArithmeticFusedZeroInitialFrame.log_start.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Module Z:=ArithmeticFusedFutureBinderActions.ArithmeticFusedFutureBinderActions.
Local Abbreviation rn:=rename_term.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Definition advanced O W a w h k D n X E0 t y:=let m:=ArithmeticFusedFutureMapChoice.visible w h in let price:=ArithmeticFusedEnvironmentWidth.limit m in
 let base:=B.base O W in let b:=B.logarithm W D X in J.package (ArithmeticJointWorkerStorage.reserved base b h) base b h Zero O
 (B.source_prefix O W D X h a) (B.target_prefix O W D X w m price h a) (src W) (startlog (worker_bound (src W)) D X)
 (Add D X) one k D n X Zero k D n X t y E0.
Section First.
Variables (G:list formula) (O K T:parameters) (W:C.parameters) (L:ArithmeticOffsetEnvironmentSetup.parameters)
 (a:B.tables) (w h k D n X E0 z:term).
Let m:=ArithmeticFusedFutureMapChoice.visible w h.
Let price:=ArithmeticFusedEnvironmentWidth.limit m.
Let SP:=B.source_prefix O W D X h a.
Let Q:=B.target_prefix O W D X w m price h a.
Let high:=B.high O W D X w m price h a.
Let f:=A.instance O W L Q high w h k D n X E0 z.
Let K0:=src W.
Let base:=B.base O W.
Let logarithm:=B.logarithm W D X.
Let clock:=startlog (worker_bound K0) D X.
Let data:=Add D X.
Variable orig:derives G (A.start O K T w k D n X E0 z).
Variable compact:derives G (Y.funded L W w h).
Variable selected:derives G (B.chosen O W D X w m price h a).
Variable ws:derives G (wf O k D).
Variable wt:derives G (wf T n X).
Let mp:=and_left _ _ _ selected.
Let spec:=and_right _ _ _ selected.
Let interp:=and_left _ _ _ (and_right _ _ _ spec).
Let mq:=and_left _ _ _ interp.
Let shared:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ spec)).
Let cost:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ spec)).
Let rc:=and_right _ _ _ (and_right _ _ _ compact).
Let mc:=and_left _ _ _ (and_right _ _ _ compact).
Let sourced:derives G (Le (syntax_bound O) (P.src_bound SP)):=ArithmeticFusedFutureSourceReserve.syntax G O.
Let sourcen:derives G (Le (normal_bound O) (P.src_bound SP)):=ArithmeticFusedFutureSourceReserve.normal G O.
Definition from_source op xs (H:derives G (ArithmeticNormalizedFacts.fact (normal_table O) (Succ (normal_bound O)) op xs)):
 derives G (ArithmeticNormalizedFacts.fact (P.src_aux SP) (Succ (P.src_bound SP)) op xs).
Proof. eapply (ArithmeticRelativeModelCarrier.two_model_fact G (normal_bound O) (P.src_bound SP) (syntax_bound O) (P.src_bound SP)
 (syntax_table O) (P.src_original SP) (normal_table O) (P.src_aux SP) op xs);
 [exact sourcen|exact sourced|exact (original_model _ _ ltac:(field orig))|exact (ArithmeticTypingOffsetSetup.source_original _ _ mp)|
 exact (normal_model _ _ ltac:(field orig))|exact (ArithmeticTypingOffsetSetup.source_auxiliary _ _ mp)|exact H]. Defined.
Definition typing_frame:derives G (ArithmeticSupportedEnvironmentInitial.frame O T SP Q).
Proof. unfold ArithmeticSupportedEnvironmentInitial.frame;repeat first [exact mp|exact mq|field orig|exact sourced|exact sourcen|
 solve [eapply transitive with (t:=w);[field orig|field cost]]|apply and_intro]. Defined.
Definition start_env:derives G (ArithmeticSupportedEnvironmentSyntax.environment O SP Q K0 z one k D n X Zero k D n X E0).
Proof.
 assert (cover:derives G (E.covers K K0)) by (unfold E.covers;repeat first [solve [eapply transitive with (t:=w);[field orig|field rc]]|apply and_intro]).
 eapply ArithmeticSupportedEnvironmentInitial.initialize;[exact typing_frame|eapply (E.environment _ O K K0 T z one k D n X E0);[field orig|exact (C.source_conditions _ _ mc)|exact cover|field orig]].
Defined.
Definition target_wf:derives G (ArithmeticNormalizedFacts.fact (P.src_aux Q) (Succ (P.src_bound Q)) ArithmeticNormalizedProgram.Wf [n;X]).
Proof. eapply (ArithmeticFusedZeroSelection.wf_at G T Q n X);[field orig|exact mq| | |exact wt]. all: eapply transitive with (t:=w);[field orig|field cost]. Defined.
Definition start_frame:derives G (J.frame SP Q K0 base logarithm h Zero clock data k D n X Zero k D n X).
Proof. apply ArithmeticJointFrameInitial.initialize;[apply B.numerical|apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left|
 exact mp|exact mq|exact (from_source _ _ ws)|exact target_wf]. Defined.
Definition start_subject:derives G (A.ready f w h price).
Proof. eapply A.bounds;[reflexivity|exact orig|exact compact|exact spec]. Defined.
Definition advance t g gv y ty0 (next:derives G (Le one h)) (typing:derives G (ty O k D t (unary TSort g)))
 (normal:derives G (ArithmeticHereditaryNormalSyntax.normal O k t)) (grade:derives G (ArithmeticCheckerFacts.fact (syntax_table O) (Succ (syntax_bound O)) Natural [g;gv]))
 (domain:derives G (ArithmeticFusedFutureComputedEntry.joined f t (unary TSort g) y ty0)):
 derives G (J.package (ArithmeticJointWorkerStorage.reserved base logarithm h) base logarithm h Zero O SP Q K0 clock data one k D n X Zero k D n X t y E0).
Proof.
 eapply (ArithmeticFusedFutureAnchoredBinder.advance G W L O high O base logarithm Zero h clock data (B.source O) (B.srct a) (B.srcn a)
 (V.input_at O W w m price h (B.data W D X h)) (B.dstt a) (B.dstn a) (B.srcm a) (B.dstm a) z k D n X Zero k D n X E0 t g gv y ty0 m);
 [exact mc|exact mp|exact shared|exact start_frame|exact start_env|exact domain|apply B.floor|exact next|unfold base,B.base;ArithmeticFusedZeroSelection.pick|
 exact (from_source _ _ ws)|exact target_wf|exact (from_source _ _ typing)|exact (from_source ArithmeticNormalizedProgram.Normal [k;t] normal)| |field orig].
 eapply ArithmeticModelCarrier.original_fact;[exact sourced|exact (original_model _ _ ltac:(field orig))|exact (ArithmeticTypingOffsetSetup.source_original _ _ mp)|exact grade].
Defined.
End First.
Section Execute.
Variables (G:list formula) (O K T:parameters) (W:C.parameters) (L:ArithmeticOffsetEnvironmentSetup.parameters)
 (a:B.tables) (w h k D n X E0 z:term).
Let m:=ArithmeticFusedFutureMapChoice.visible w h.
Let price:=ArithmeticFusedEnvironmentWidth.limit m.
Let SP:=B.source_prefix O W D X h a.
Let Q:=B.target_prefix O W D X w m price h a.
Let high:=B.high O W D X w m price h a.
Let f:=A.instance O W L Q high w h k D n X E0 z.
Let K0:=src W.
Let base:=B.base O W.
Let logarithm:=B.logarithm W D X.
Let clock:=startlog (worker_bound K0) D X.
Let data:=Add D X.
Variable orig:derives G (A.start O K T w k D n X E0 z).
Variable compact:derives G (Y.funded L W w h).
Variable selected:derives G (B.chosen O W D X w m price h a).
Variable ws:derives G (wf O k D).
Variable wt:derives G (wf T n X).
Definition run t g gv parent X0 (next:derives G (Le one h)) (small:derives G (And (Le z w) (And (Le X w) (And (Le t w) (Le (unary TSort g) w)))))
 (typing:derives G (ty O k D t (unary TSort g))) (normal:derives G (ArithmeticHereditaryNormalSyntax.normal O k t))
 (grade:derives G (ArithmeticCheckerFacts.fact (syntax_table O) (Succ (syntax_bound O)) Natural [g;gv]))
 (ih:derives G (ArithmeticFusedFutureSupportedPrior.prior f price price parent)) (earlier:derives G (Le (Succ t) parent))
 (result:forall J r,mv G J r->forall y ty0,derives J (ArithmeticFusedFutureComputedEntry.joined (F.ren r f) (rn r t) (rn r (unary TSort g)) y ty0)->
 derives J (advanced (rename_parameters r O) (C.rename_parameters r W) (Z.tables r a) (rn r w) (rn r h) (rn r k) (rn r D) (rn r n) (rn r X) (rn r E0) (rn r t) y)->
 derives J (rename_formula r X0)):derives G X0.
Proof.
 pose proof (ArithmeticFusedFutureChildExecution.run G O K T W L Q high w h k D n X E0 z t (unary TSort g) parent orig (start_subject G O K T W L a w h k D n X E0 z orig compact selected) small typing normal wt ih earlier) as values.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact values]. pose (r:=fun i:nat=>2+i).
 match goal with |-derives (?X1::?J1) _=>pose proof (here J1 X1) as domain;assert (shift:mv G (X1::J1) r) by apply ArithmeticFusedZeroFrameWitnesses.raised end.
 eapply (result _ r shift (Var 1) (Var 0));[exact domain|].
 pose proof (shift _ orig) as old';rewrite A.start_ren in old'.
 pose proof (shift _ compact) as comp';rewrite Y.funded_ren in comp'.
 pose proof (shift _ selected) as choice';rewrite Z.choice_ren in choice'.
 unfold m,price in choice';rewrite ArithmeticFusedEnvironmentWidth.limit_ren,!ArithmeticFusedFutureMapChoice.visible_ren in choice'.
 pose proof (shift _ ws) as ws';unfold wf in ws';rewrite ArithmeticCheckerFacts.fact_rename in ws'.
 pose proof (shift _ wt) as wt';unfold wf in wt';rewrite ArithmeticCheckerFacts.fact_rename in wt'.
 pose proof (shift _ next) as nxt;pose proof (shift _ typing) as typ';rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in typ'.
 pose proof (shift _ normal) as norm';rewrite ArithmeticHereditaryNormalSyntax.normal_rename in norm'.
 pose proof (shift _ grade) as g';rewrite ArithmeticCheckerFacts.fact_rename in g'.
 match type of domain with derives ?J0 _=>change (derives J0 (ArithmeticFusedFutureComputedEntry.joined (F.ren r f) (rn r t) (rn r (unary TSort g)) (Var 1) (Var 0))) in domain end.
 unfold f,Q,high in domain;rewrite Z.instance_ren,Z.target_ren,Z.high_ren in domain;unfold price,m in domain;rewrite ArithmeticFusedEnvironmentWidth.limit_ren,!ArithmeticFusedFutureMapChoice.visible_ren,ArithmeticArgumentPruning.unary_rename in domain.
 exact (advance _ (rename_parameters r O) (rename_parameters r K) (rename_parameters r T) (C.rename_parameters r W) (ArithmeticOffsetEnvironmentSetup.rename_parameters r L) (Z.tables r a) (rn r w) (rn r h) (rn r k) (rn r D) (rn r n) (rn r X) (rn r E0) (rn r z) old' comp' choice' ws' wt' (rn r t) (rn r g) (rn r gv) (Var 1) (Var 0) nxt typ' norm' g' domain).
Defined.
End Execute.
End ArithmeticFusedFutureFirstBinder.
Print Assumptions ArithmeticFusedFutureFirstBinder.advance.

Print Assumptions ArithmeticFusedFutureFirstBinder.run.
