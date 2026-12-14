(** Execute a rank-one child after a physical binder lift. The
    shortened target horizon and actual local source are read from the
    anchored frame, while the maps and compact worker retain their original
    bounds. Evaluation uses the real local joint environment and the
    induction hypothesis for either the proper subject or the actual typing
    premise. The latter includes hidden classifier premises. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticCallBounds ArithmeticScopeCarrier ArithmeticNormalCallBounds ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinderPrefixes ArithmeticHereditaryProgram ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionOperations ArithmeticHereditaryNaturalitySetup ArithmeticOffsetEnvironmentSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount ArithmeticTypedOffsetPrefix
 ArithmeticFixedOriginInterpretation ArithmeticOffsetSubstitutionSetup ArithmeticSupportedLiftNumerics ArithmeticUniformRawReplacement ArithmeticPolynomialEnvironmentScopeRecovery ArithmeticJointEnvironment
 ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureCurrent ArithmeticFusedFutureFrameAnchor ArithmeticFusedFutureLiftedBudget ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureMapChoice ArithmeticFusedFutureCompactChoice
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureRankOne ArithmeticFusedRankOneReplaySyntax ArithmeticFusedFutureEnvironmentStep ArithmeticFusedFutureTyping ArithmeticFusedFutureNaturality ArithmeticFusedFutureSupportedPrior ArithmeticFusedFutureSupportedChild ArithmeticFusedFutureComputedEntry ArithmeticFusedEnvironmentWidth ArithmeticFusedTerminalEnvironment ArithmeticFusedWorkerRow ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroSelection ArithmeticFusedFutureSibling.
From PTSrk.SelfConsistency Require Import ArithmeticFusedFutureTypedInvariant ArithmeticFusedFutureTypedChild ArithmeticFusedWorkerLeaves ArithmeticNumericEnvelopes ArithmeticTypingLeafSteps
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedLeaves.
Module ArithmeticFusedFuturePhysicalChild.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module E:=ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module B:=ArithmeticFusedFutureBinderChoice.ArithmeticFusedFutureBinderChoice.
Module V:=ArithmeticFusedFutureObserverChoice.ArithmeticFusedFutureObserverChoice.
Module F:=ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Module K:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module L:=ArithmeticOffsetEnvironmentSetup.ArithmeticOffsetEnvironmentSetup.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module M:=ArithmeticFusedFutureMapChoice.ArithmeticFusedFutureMapChoice.
Module Y:=ArithmeticFusedFutureCompactChoice.ArithmeticFusedFutureCompactChoice.
Module R:=ArithmeticFusedRankOneReplaySyntax.ArithmeticFusedRankOneReplaySyntax.
Module Z:=ArithmeticFusedFutureLiftedBudget.ArithmeticFusedFutureLiftedBudget.
Module U:=ArithmeticFusedFutureCurrent.ArithmeticFusedFutureCurrent.
Module C:=ArithmeticFusedFutureComputedEntry.ArithmeticFusedFutureComputedEntry.
Local Abbreviation one:=(Succ Zero).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Local Ltac piece H:=solve [field H].
Definition source_floor S:=ArithmeticFusedZeroSelection.sum [syntax_bound S;normal_bound S;ArithmeticScopeCarrier.scope_limit (syntax_bound S);ArithmeticScopeCarrier.scope_limit (V.vis S);ArithmeticNormalCallBounds.both_head (V.vis S) (V.vis S)].
Section Child.
Variables (G:list formula) (O N:parameters) (W:K.parameters) (maps:L.parameters) (a:B.tables) (R0 Nc Rw Iw:term) (q:nat->term) (C0 D0 w h:term) (v:E.frame) (credit:term).
Let width:=Z.width w h.
Let m:=M.visible width h.
Let price:=ArithmeticFusedEnvironmentWidth.limit m.
Let s:=E.Setup O N W maps a R0 Nc Rw Iw q C0 D0 width m credit h.
Let P:=E.target s.
Let J:=E.interpretation s.
Let S:=E.classifier s.
Let e:=E.remaining v.
Let n:=E.depth v.
Let k:=E.arity v.
Let D:=E.context v.
Let X:=E.domain v.
Let Z0:=E.env v.
Let Q0:=ArithmeticTypingOffsetReamount.at_amount P e (E.insertion v).
Let f:=E.local s v.
Let K0:=K.source W.
Let tr:=K.transport W.
Variables (fund:derives G (Y.funded maps W width h)) (start:derives G (E.start s v)) (store:derives G (E.stored s v))
 (small:derives G (Le (source_floor S) w)) (prof:derives G (Z.state K0 N w (E.passed v) n k Z0))
 (new_horizon:derives G (ArithmeticTypingOffsetSetup.conditions Q0)).
Let old:=and_left _ _ _ start.
Let spec:=and_right _ _ _ old.
Let interp:=and_left _ _ _ (and_right _ _ _ spec).
Let mp:=and_left _ _ _ interp.
Let shared:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ spec)).
Let cc:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ spec)).
Let mj:=and_left _ _ _ (and_right _ _ _ interp).
Let cm:=and_left _ _ _ (and_right _ _ _ fund).
Let mf:=and_left _ _ _ fund.
Let rc:=and_right _ _ _ (and_right _ _ _ fund).
Let mk:=K.source_conditions _ _ cm.
Let frame:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ start))).
Let prefixes:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ frame))).
Let replay:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ start)))))))).
Definition classes:derives G (conditions S). Proof. field start. Defined.
Definition dsmall:derives G (Le (E.passed v) h).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|field start]. Defined.
Definition esmall:derives G (Le e h).
Proof. eapply transitive;[apply ArithmeticDigitBounds.extend_left|field start]. Defined.
Let fields:=ArithmeticFusedZeroBinderBudget.fields _ w h (E.passed v) n k Z0 w ltac:(field prof) dsmall (reflexive _ _).
Let ww:derives G (Le w width):=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ fields)).
Let wm:derives G (Le width m).
Proof. unfold m,M.visible;ArithmeticFusedZeroSelection.pick. Defined.
Let mw:derives G (Le m price):=ArithmeticAdditionCancellation.extend_right _ _ _.
Definition depth:derives G (Le (Add n e) m).
Proof. eapply transitive with (t:=Add width h);[apply ArithmeticAdditionOrder.monotone;[field fields|exact esmall]|unfold m,M.visible;ArithmeticFusedZeroSelection.pick]. Defined.
Definition high_s t (H:derives G (Le t w)):derives G (Le t (syntax_bound J)).
Proof. eapply transitive;[exact (transitive _ _ _ _ H ww)|eapply transitive with (t:=syntax_bound K0);[field rc|field cc]]. Defined.
Definition high_n t (H:derives G (Le t w)):derives G (Le t (normal_bound J)).
Proof. eapply transitive;[exact (transitive _ _ _ _ H ww)|eapply transitive with (t:=normal_bound K0);[field rc|field cc]]. Defined.
Definition target:derives G (ArithmeticFusedFutureTyping.interpretation Q0 J).
Proof. unfold ArithmeticFusedFutureTyping.interpretation;repeat first [exact new_horizon|exact mj|field interp|apply and_intro]. Defined.
Definition fixed:derives G (ArithmeticFusedFutureEnvironmentStep.fixed W maps J m).
Proof. assert (rr:derives G (R.room J K0 m)) by (unfold R.room;repeat first [exact mj|exact mk|field cc|field rc|apply and_intro]).
 unfold ArithmeticFusedFutureEnvironmentStep.fixed;repeat first [exact cm|exact rr|field mf|field rc|field cc|apply and_intro]. Defined.
Definition models:derives G (F.models f).
Proof. unfold F.models;change (Q.amount (F.prefixes f)) with e.
 assert (ss:derives G (Le (syntax_bound S) w)) by (eapply transitive;[|exact small];unfold source_floor;ArithmeticFusedZeroSelection.pick).
 assert (cap:derives G (Le (ArithmeticScopeCarrier.scope_limit (syntax_bound S)) (syntax_bound J))) by (apply high_s;eapply transitive;[|exact small];unfold source_floor;ArithmeticFusedZeroSelection.pick).
 repeat first [exact fixed|exact target|exact classes|exact depth|exact cap|piece cc|piece rc|piece mf|
 solve [eapply transitive;[exact esmall|first [field mf|field cc]]]|solve [eapply transitive;[|exact wm];field fields]|solve [eapply transitive;[exact ss|exact (transitive _ _ _ _ ww wm)]]|apply and_intro].
Defined.
Definition initial:derives G (F.initial f).
Proof. apply and_intro;[exact models|apply and_intro;[field replay|apply and_intro;[|field prof]]].
 eapply (ArithmeticPolynomialEnvironmentScopeRecovery.recover _ (syntax_bound K0) (syntax_table K0) (worker_bound K0) (worker_table K0) (L.base_bound maps) (L.base_table maps) (L.source_bound maps) (L.source_table maps));
 [exact (original_model _ _ mk)|exact (worker_model _ _ mk)|exact (L.base_model _ _ ltac:(field mf))|exact (L.source_model _ _ ltac:(field mf))|field mf|field prof|].
 eapply transitive;[|field mf];apply ArithmeticUniformRawReplacement.environment_bound;field fields.
Defined.
Definition allocated:derives G (C.allocation f tr).
Proof. unfold C.allocation,ArithmeticFusedFutureNaturality.aligned;repeat first [exact (K.transport_conditions _ _ cm)|exact new_horizon|piece mf|piece cc|
 solve [eapply transitive;[|exact (K.source_syntax_include _ _ cm)];field rc]|solve [eapply transitive;[|exact (ArithmeticWorkerConstructionOperations.source_worker_cover _ _ cm)];field rc]|apply and_intro].
Defined.
Definition seed:derives G (Le D (ArithmeticFixedOriginInterpretation.seed P)).
Proof. eapply transitive;[field frame|eapply transitive;[eapply ArithmeticFusedFutureFrameAnchor.data_bound;exact frame|apply ArithmeticSupportedLiftNumerics.data_seed]].
Defined.
Definition now:derives G (U.local f).
Proof. apply and_intro;[exact target|]. eapply (U.zero_world _ P e (E.insertion v) (E.target_depth v) D0 (E.passed v));[exact mp|field prefixes|field prefixes|exact seed]. Defined.
Definition wellformed:derives G (ArithmeticFusedWorkerRow.wf J n D).
Proof. eapply ArithmeticBinderPrefixes.first;[apply symmetry;field prefixes|field (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ prefixes)))]. Defined.
Definition environment:derives G (ArithmeticJointEnvironment.environment S J J price one k X n D Z0).
Proof. eapply (ArithmeticFusedTerminalEnvironment.environment _ S K0 J J);[exact mk|exact mj|unfold ArithmeticFusedTerminalEnvironment.covers;repeat first [field cc|apply and_intro]|].
 exact (U.base _ f now ltac:(field prof) ltac:(field prof) (E.entries _ s v start store)).
Defined.
Definition replace_credit (paid:derives G (Le price credit)):derives G (Le (V.rep m price) (worker_bound J)).
Proof. eapply transitive;[|exact (let t:derives G (Le (V.rep m credit) (worker_bound J)):=ltac:(field cc) in t)].
 unfold V.rep;do 6 (apply ArithmeticStructuralCallBounds.pair_monotone;[first [apply reflexive|exact paid]|]);apply reflexive.
Defined.
Definition typing_credit (paid:derives G (Le price credit)):
 derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [m;ArithmeticFixedOriginInterpretation.seed P;price;price]) (normal_bound J)).
Proof. eapply transitive;[|exact (let t:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [m;ArithmeticFixedOriginInterpretation.seed P;credit;credit]) (normal_bound J)):=ltac:(field cc) in t)].
 do 5 (apply ArithmeticStructuralCallBounds.pair_monotone;[first [apply reflexive|exact paid]|]);apply reflexive.
Defined.
Definition prepared t A (paid:derives G (Le price credit)) (ty:derives G (typing S k X t A)):
 derives G (And (C.resources f tr price t A) (And (ArithmeticFusedWorkerRow.data price t A price)
 (ArithmeticFusedWorkerRow.room J price one n D Z0 t A))).
Proof.
 assert (bb:forall i,derives G (Le (nth i [k;X;t;A] Zero) m)).
 { intro i;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ (Succ (normal_bound S)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;X;t;A] i ty)|].
   eapply transitive;[|exact (transitive _ _ _ _ ww wm)]. eapply transitive;[|exact small];unfold source_floor;ArithmeticFusedZeroSelection.pick. }
 assert (t0:derives G (Le t m)) by exact (bb 2). assert (a0:derives G (Le A m)) by exact (bb 3).
 assert (tb:derives G (Le t price)) by exact (transitive _ _ _ _ t0 mw). assert (ab:derives G (Le A price)) by exact (transitive _ _ _ _ a0 mw).
 pose proof (replace_credit paid) as rh;pose proof (typing_credit paid) as th.
 assert (ss:derives G (ArithmeticFusedFutureRankOne.fixed tr maps Q0 S K0 J m price k n t A)).
 { unfold ArithmeticFusedFutureRankOne.fixed;repeat first [exact (K.transport_conditions _ _ cm)|piece fixed|exact target|exact classes|exact (K.source_syntax_include _ _ cm)|
   exact (ArithmeticWorkerConstructionOperations.source_worker_cover _ _ cm)|exact depth|exact t0|exact a0|exact tb|exact ab|exact rh|exact th|piece cc|piece models|
   solve [apply high_s;eapply transitive;[|exact small];unfold source_floor,V.vis;ArithmeticFusedZeroSelection.pick]|
   solve [apply high_n;eapply transitive;[|exact small];unfold source_floor,V.vis;ArithmeticFusedZeroSelection.pick]|apply and_intro]. }
 assert (room:derives G (ArithmeticFusedWorkerRow.room J price one n D Z0 t A)).
 { unfold ArithmeticFusedWorkerRow.room;apply and_intro;[exact tb|apply and_intro;[exact ab|apply and_intro]].
   - eapply transitive;[|exact rh];unfold V.rep;apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
     do 5 (apply ArithmeticStructuralCallBounds.pair_monotone;[first [apply reflexive|exact t0|solve [eapply transitive;[|exact wm];field fields]]|]);apply reflexive.
   - apply and_intro;[eapply transitive;[|exact rh];unfold V.rep;apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|];
     do 5 (apply ArithmeticStructuralCallBounds.pair_monotone;[first [apply reflexive|exact a0|solve [eapply transitive;[|exact wm];field fields]]|]);apply reflexive|].
     eapply transitive;[|exact th];apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
     do 4 (apply ArithmeticStructuralCallBounds.pair_monotone;[first [apply reflexive|exact seed|solve [eapply transitive;[|exact wm];field fields]]|]);apply reflexive. }
 apply and_intro;[unfold C.resources;apply and_intro;[exact initial|apply and_intro;assumption]|apply and_intro;[|exact room]].
 unfold ArithmeticFusedWorkerRow.data;repeat first [apply reflexive|exact tb|exact ab|apply and_intro].
Defined.
Definition run_within t A parent (paid:derives G (Le price credit)) (ty:derives G (typing S k X t A)) (nf:derives G (ArithmeticHereditaryNormalSyntax.normal S k t))
 (ix:derives G (Le (Succ t) parent)) (ih:derives G (ArithmeticFusedFutureSupportedPrior.prior f price price parent)):
 derives G (C.result f price t A).
Proof.
 pose proof (prepared t A paid ty) as P0;pose proof (E.entries _ s v start store) as entries.
 assert (ready:derives G (ArithmeticFusedFutureSupportedChild.start f tr price price t A parent)).
 { unfold ArithmeticFusedFutureSupportedChild.start;repeat first [piece P0|exact entries|exact nf|exact ix|exact ih|apply and_intro]. }
 eapply (ArithmeticFusedFutureSupportedChild.construct _ f tr price price t A price parent);
 [exact ready|exact allocated|field P0|field P0|exact wellformed|exact environment].
Defined.
Definition typed_run_within t A (paid:derives G (Le price credit)) (ty:derives G (typing S k X t A)) (nf:derives G (ArithmeticHereditaryNormalSyntax.normal S k t))
 (ih:derives G (ArithmeticFusedFutureTypedInvariant.spec f price price t A)):
 derives G (C.result f price t A).
Proof.
 pose proof (prepared t A paid ty) as P0;pose proof (E.entries _ s v start store) as entries.
 assert (ready:derives G (ArithmeticFusedFutureTypedChild.start f tr price price t A)).
 { unfold ArithmeticFusedFutureTypedChild.start;repeat first [piece P0|exact entries|exact nf|exact ih|apply and_intro]. }
 eapply (ArithmeticFusedFutureTypedChild.construct _ f tr price price t A price);
 [exact ready|exact allocated|field P0|field P0|exact wellformed|exact environment].
Defined.
Definition leaf_setup (paid:derives G (Le price credit)):
 derives G (ArithmeticFusedWorkerLeaves.setup S J price price).
Proof. unfold ArithmeticFusedWorkerLeaves.setup;repeat first [exact classes|exact mj|apply reflexive|apply and_intro].
 eapply transitive;[apply ArithmeticNumericEnvelopes.head_monotone;exact paid|field cc].
Defined.
Definition leaf (kind:bool) code A (paid:derives G (Le price credit))
 (ty:derives G (typing S k X (unary (ArithmeticTypingLeafSteps.tag kind) code) A))
 (nf:derives G (ArithmeticHereditaryNormalSyntax.normal S k (unary (ArithmeticTypingLeafSteps.tag kind) code))):
 derives G (C.result f price (unary (ArithmeticTypingLeafSteps.tag kind) code) A).
Proof. apply typed_run_within;[exact paid|exact ty|exact nf|].
 apply ArithmeticFusedFutureTypedInvariant.leaf;exact (leaf_setup paid).
Defined.
End Child.
Definition run G O N W maps a R0 Nc Rw Iw q C0 D0 w h v:=
 let price:=ArithmeticFusedEnvironmentWidth.limit (M.visible (Z.width w h) h) in
 fun fund start store small prof horizon t A parent=>run_within G O N W maps a R0 Nc Rw Iw q C0 D0 w h v price fund start store small prof horizon t A parent (reflexive _ _).
Definition typed_run G O N W maps a R0 Nc Rw Iw q C0 D0 w h v:=
 let price:=ArithmeticFusedEnvironmentWidth.limit (M.visible (Z.width w h) h) in
 fun fund start store small prof horizon t A=>typed_run_within G O N W maps a R0 Nc Rw Iw q C0 D0 w h v price fund start store small prof horizon t A (reflexive _ _).
Definition guarded_leaf G O N W maps a R0 Nc Rw Iw q C0 D0 w h v credit:=
 let width:=Z.width w h in let m:=M.visible width h in let price:=ArithmeticFusedEnvironmentWidth.limit m in
 let s:=E.Setup O N W maps a R0 Nc Rw Iw q C0 D0 width m credit h in
 fun fund start kept small prof horizon kind code A paid ty nf=>
 ArithmeticFusedFutureGuardedLeaves.result G kind s v code A price start kept ty
  (leaf G O N W maps a R0 Nc Rw Iw q C0 D0 w h v credit fund start
   (ArithmeticFusedFutureGuardedFrame.ordinary_storage _ _ _ kept) small prof horizon kind code A paid ty nf).
End ArithmeticFusedFuturePhysicalChild.
Print Assumptions ArithmeticFusedFuturePhysicalChild.run.
Print Assumptions ArithmeticFusedFuturePhysicalChild.typed_run.
Print Assumptions ArithmeticFusedFuturePhysicalChild.leaf.
Print Assumptions ArithmeticFusedFuturePhysicalChild.guarded_leaf.
