(** Assemble rank-one physical products and abstractions from their actual child witnesses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticCallBounds ArithmeticScopeCarrier ArithmeticNormalCallBounds ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinderPrefixes ArithmeticHereditaryProgram ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionOperations ArithmeticHereditaryNaturalitySetup ArithmeticOffsetEnvironmentSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount ArithmeticTypedOffsetPrefix
 ArithmeticFixedOriginInterpretation ArithmeticOffsetSubstitutionSetup ArithmeticSupportedLiftNumerics ArithmeticUniformRawReplacement ArithmeticPolynomialEnvironmentScopeRecovery ArithmeticJointEnvironment
 ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureCurrent ArithmeticFusedFutureFrameAnchor ArithmeticFusedFutureLiftedBudget ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureMapChoice ArithmeticFusedFutureCompactChoice
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureRankOne ArithmeticFusedRankOneReplaySyntax ArithmeticFusedFutureEnvironmentStep ArithmeticFusedFutureTyping ArithmeticFusedFutureNaturality ArithmeticFusedFutureSupportedPrior ArithmeticFusedFutureSupportedChild ArithmeticFusedFutureComputedEntry ArithmeticFusedEnvironmentWidth ArithmeticFusedTerminalEnvironment ArithmeticFusedWorkerRow ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroSelection ArithmeticFusedFutureSibling ArithmeticFusedFutureRankOneResult ArithmeticFusedFuturePhysicalChild ArithmeticFusedFutureBinderReturn ArithmeticFusedFuturePhysicalShift ArithmeticFusedBinderAssembly ArithmeticPolynomialWorkerScope ArithmeticFusedDomainQuotation ArithmeticModelCarrier StructuralCodes ArithmeticSupportedLiftResult ArithmeticTypedReplacementSyntax.
Module ArithmeticFusedFuturePhysicalAssembly.
Import StructuralCodes.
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
Module H:=ArithmeticFusedFuturePhysicalChild.ArithmeticFusedFuturePhysicalChild.
Module A0:=ArithmeticFusedBinderAssembly.ArithmeticFusedBinderAssembly.
Module T:=ArithmeticFusedFutureBinderReturn.ArithmeticFusedFutureBinderReturn.
Module Narrow:=ArithmeticFusedFutureRankOneResult.ArithmeticFusedFutureRankOneResult.
Definition credit_limit m:=let p:=ArithmeticFusedEnvironmentWidth.limit m in
 ArithmeticFusedZeroSelection.sum [p;binary TPi p p;binary TLam p p;ArithmeticPolynomialWorkerScope.capacity p;ArithmeticFusedDomainQuotation.capacity p].
Section Assembly.
Variables (G:list formula) (O N:parameters) (W:K.parameters) (maps:L.parameters) (a:B.tables) (R0 Nc Rw Iw:term) (q:nat->term) (C0 D0 w h:term) (v:E.frame).
Let width:=Z.width w h.
Let m:=M.visible width h.
Let price:=ArithmeticFusedEnvironmentWidth.limit m.
Let credit:=credit_limit m.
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
 (small:derives G (Le (H.source_floor S) w)) (prof:derives G (Z.state K0 N w (E.passed v) n k Z0))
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
Let env:=H.environment G O N W maps a R0 Nc Rw Iw q C0 D0 w h v credit fund start store prof new_horizon.
Let seed:=H.seed G O N W maps a R0 Nc Rw Iw q C0 D0 w h v credit start.
Let hs:=H.high_s G O N W maps a R0 Nc Rw Iw q C0 D0 w h v credit fund start prof.
Let hn:=H.high_n G O N W maps a R0 Nc Rw Iw q C0 D0 w h v credit fund start prof.
Let mS:derives G (conditions S):=ltac:(field start).
Let ds:derives G (Le (E.passed v) h):=ltac:(eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|field start]).
Let fields:=ArithmeticFusedZeroBinderBudget.fields _ w h (E.passed v) n k Z0 w ltac:(field prof) ds (reflexive _ _).
Let wm:derives G (Le width m):=ltac:(unfold m,M.visible;ArithmeticFusedZeroSelection.pick).
Let mpay:derives G (Le m price):=ArithmeticAdditionCancellation.extend_right _ _ _.
Definition pay:derives G (Le price credit). Proof. unfold credit,credit_limit;ArithmeticFusedZeroSelection.pick. Defined.
Local Ltac floor0:=eapply transitive;[|exact small];unfold H.source_floor;ArithmeticFusedZeroSelection.pick.
Definition source_fact op xs (F0:derives G (fact (syntax_table S) (Succ (syntax_bound S)) op xs)):derives G (fact (syntax_table J) (Succ (syntax_bound J)) op xs).
Proof. eapply (ArithmeticModelCarrier.original_fact _ (syntax_bound S) (syntax_bound J) (syntax_table S) (syntax_table J));[apply hs;floor0|exact (original_model _ S mS)|exact (original_model _ J mj)|exact F0]. Defined.
Definition before:derives G (Le credit (syntax_bound J)).
Proof. eapply transitive;[|exact (ArithmeticTypingOffsetModels.source_target_bound _ _ mp)].
 change (derives G (Le credit (V.input_at O W width m credit h (B.data W C0 D0 h)))).
 eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];unfold V.input;ArithmeticFusedZeroSelection.pick.
Defined.
Definition observed_normal:derives G (Le credit (normal_bound J)).
Proof. exact (transitive _ _ _ _ before (ArithmeticTypingOffsetSetup.original_auxiliary_capacity _ _ mp)). Defined.
Definition ready t A (ty:derives G (typing S k X t A)):derives G (Narrow.ready S J m k X n Z0 t A).
Proof.
 assert (bb:forall i,derives G (Le (nth i [k;X;t;A] Zero) m)).
 { intro i;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ (Succ (normal_bound S)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;X;t;A] i ty)|].
   eapply transitive;[floor0|eapply transitive;[field fields|exact wm]]. }
 change (derives G (Narrow.ready S J m k X n Z0 t A));unfold Narrow.ready.
 repeat first [exact mS|exact mj|exact ty|piece env|exact (bb 2)|exact (bb 3)|solve [apply hs;floor0]|solve [apply hn;floor0]|solve [eapply transitive;[|exact wm];field fields]|apply and_intro].
Defined.
Definition room t A (ty:derives G (typing S k X t A)):derives G (ArithmeticFusedWorkerRow.room J credit one n D Z0 t A).
Proof. pose proof (ready _ _ ty) as Ready0.
 assert (small0:forall z,derives G (Le z m)->derives G (Le z credit)) by (intros z bz;exact (transitive _ _ _ _ bz (transitive _ _ _ _ mpay pay))).
 assert (head:forall z,derives G (Le z m)->derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [one;n;Z0;z;credit]) (worker_bound J))).
 { intros z bz;eapply transitive with (t:=V.rep m credit);[|field cc].
   do 6 (apply ArithmeticStructuralCallBounds.pair_monotone;[first [apply reflexive|exact bz|field Ready0]|]);apply reflexive. }
 unfold ArithmeticFusedWorkerRow.room;do 2 (apply and_intro;[apply small0;field Ready0|]);do 2 (apply and_intro;[apply head;field Ready0|]).
 eapply transitive with (t:=ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [m;ArithmeticFixedOriginInterpretation.seed P;credit;credit]);[|field cc].
 do 5 (apply ArithmeticStructuralCallBounds.pair_monotone;[first [apply reflexive|exact seed|field Ready0]|]);apply reflexive.
Defined.
Variables (A b X0 H0 ec Ic:term) (a0:nat->term).
Let ch:=T.setup s v a0. Let vc:=T.frame s v A X0 H0 ec Ic.
Let fc:=E.local ch vc.
Variables (fresh:derives G (conditions (T.worker s v a0)))
 (lifted:derives G (ArithmeticSupportedLiftResult.point S (E.source s) P (T.worker s v a0) (E.storage vc) one (E.source_depth v) C0 (E.target_depth v) D0 (E.passed v) k X n D A X0 Z0 H0)).
Let shift:=ArithmeticFusedFuturePhysicalShift.target G s v w A X0 H0 ec Ic a0 start fund prof small fresh lifted.
Local Abbreviation sort i:=(unary TSort i).
Local Abbreviation result t q:=(ArithmeticTypedReplacementSyntax.result S J price (worker_bound J) (worker_table J) one k X n D Z0 t q).
Local Ltac budget:=eapply transitive with (t:=credit);[unfold credit,credit_limit;ArithmeticFusedZeroSelection.pick|first [exact before|exact observed_normal]].
Definition product Y0 V0 K1 g i bg bi gg gi
 (ty:derives G (typing S k X (binary TPi A b) (sort gg)))
 (domain:derives G (C.joined f A (sort g) X0 V0))
 (body:derives G (C.joined fc b (sort bg) Y0 K1))
 (sg:derives G (A0.grade S g i)) (sb:derives G (A0.grade S bg bi)) (st:derives G (A0.grade S gg gi)) (mx:derives G (A0.maximum S i bi gi))
 (bx:derives G (Le X0 price)) (by0:derives G (Le Y0 price)):derives G (result (binary TPi A b) (sort gg)).
Proof.
 eapply (Narrow.repack _ S J m credit k X n D Z0);[apply ready,ty|].
 eapply (A0.product _ S J price credit one k X n D Z0 A b X0 V0 Y0 K1 H0 g i bg bi gg gi);
 [exact mj|field env|exact shift|field domain|field body|apply source_fact,sg|apply source_fact,sb|apply source_fact,st|apply source_fact,mx|exact bx|exact by0|unfold credit,credit_limit;ArithmeticFusedZeroSelection.pick|eapply transitive;[|exact mpay];eapply transitive;[|exact wm];field fields|budget|budget|apply room,ty].
Defined.
Definition abstraction t Y0 U0 V0 K1 K2 g i bg bi
 (ty:derives G (typing S k X (binary TLam A t) (binary TPi A b)))
 (domain:derives G (C.joined f A (sort g) X0 V0))
 (codomain:derives G (C.joined fc b (sort bg) Y0 K1)) (body:derives G (C.joined fc t b U0 K2))
 (sg:derives G (A0.grade S g i)) (sb:derives G (A0.grade S bg bi))
 (bx:derives G (Le X0 price)) (by0:derives G (Le Y0 price)) (bu:derives G (Le U0 price)):
 derives G (result (binary TLam A t) (binary TPi A b)).
Proof.
 eapply (Narrow.repack _ S J m credit k X n D Z0);[apply ready,ty|].
 eapply (A0.lambda _ S J price credit one k X n D Z0 A b t X0 V0 Y0 K1 U0 K2 H0 g i bg bi);
 [exact mj|field env|exact shift|field domain|field codomain|field body|apply source_fact,sg|apply source_fact,sb|exact bx|exact by0|exact bu|unfold credit,credit_limit;ArithmeticFusedZeroSelection.pick|unfold credit,credit_limit;ArithmeticFusedZeroSelection.pick|eapply transitive;[|exact mpay];eapply transitive;[|exact wm];field fields|budget|budget|apply room,ty].
Defined.
End Assembly.
End ArithmeticFusedFuturePhysicalAssembly.
Print Assumptions ArithmeticFusedFuturePhysicalAssembly.product.
Print Assumptions ArithmeticFusedFuturePhysicalAssembly.abstraction.
