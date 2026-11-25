(** Initialize the actual rank-one physical frame before any binder is traversed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier
 ArithmeticOffsetEnvironmentSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetInsertion
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureSourceReserve ArithmeticFusedFutureCompactChoice ArithmeticFusedFuturePhysicalAssembly ArithmeticFusedFuturePhysicalChild ArithmeticFusedFutureSourceObserver ArithmeticFusedFutureCommonObserver ArithmeticFusedFutureSingleSource ArithmeticFusedTerminalEnvironment ArithmeticFusedFutureLiftedBudget ArithmeticFusedFutureLiftedReplay
 ArithmeticJointEnvironment ArithmeticSupportedEnvironmentSyntax ArithmeticSupportedEnvironmentInitial ArithmeticJointFrameSyntax ArithmeticJointFrameInitial ArithmeticFusedWorkerRow ArithmeticFusedZeroSelection ArithmeticFusedZeroInitialFrame ArithmeticFusedZeroBinderBudget ArithmeticRetainedLambdaMemory ArithmeticRetainedLambdaMemoryInitial ArithmeticOffsetIdentityBudget.
Module ArithmeticFusedFuturePhysicalRoot.
Import StructuralCodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation one:=(Succ Zero).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Local Ltac piece H:=solve [field H].
Local Abbreviation wf:=ArithmeticFusedWorkerRow.wf.
Local Abbreviation aux V N op xs:=(fact N (Succ V) (ArithmeticNormalizedProgram.slot op) xs).
Definition basis O T0 K0 S k n en:=ArithmeticFusedZeroSelection.sum [ArithmeticFusedFuturePhysicalChild.source_floor S;k;n;en;syntax_bound O;syntax_bound T0;normal_bound T0;syntax_bound K0;worker_bound K0;normal_bound K0;entry_bound K0;ArithmeticOffsetIdentityBudget.reserve O;ArithmeticOffsetIdentityBudget.reserve T0;ArithmeticFusedZeroSelection.old O;ArithmeticFusedZeroSelection.old T0].
Definition original_reserve G O T0 K0 S k n en h:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O)
 (ArithmeticFusedFutureLiftedBudget.width (basis O T0 K0 S k n en) h)).
Proof. eapply transitive with (t:=basis O T0 K0 S k n en);[unfold basis;ArithmeticFusedZeroSelection.pick|].
 unfold ArithmeticFusedFutureLiftedBudget.width,ArithmeticFusedZeroBinderBudget.data;
 eapply transitive;apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition target_reserve G O T0 K0 S k n en h:derives G (Le (ArithmeticOffsetIdentityBudget.reserve T0)
 (ArithmeticFusedFutureLiftedBudget.width (basis O T0 K0 S k n en) h)).
Proof. eapply transitive with (t:=basis O T0 K0 S k n en);[unfold basis;ArithmeticFusedZeroSelection.pick|].
 unfold ArithmeticFusedFutureLiftedBudget.width,ArithmeticFusedZeroBinderBudget.data;
 eapply transitive;apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition original_source_reserve G O T0 K0 S k n en h:derives G (Le (ArithmeticFusedZeroSelection.old O)
 (ArithmeticFusedFutureLiftedBudget.width (basis O T0 K0 S k n en) h)).
Proof. eapply transitive with (t:=basis O T0 K0 S k n en);[unfold basis;ArithmeticFusedZeroSelection.pick|].
 unfold ArithmeticFusedFutureLiftedBudget.width,ArithmeticFusedZeroBinderBudget.data;
 eapply transitive;apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition target_source_reserve G O T0 K0 S k n en h:derives G (Le (ArithmeticFusedZeroSelection.old T0)
 (ArithmeticFusedFutureLiftedBudget.width (basis O T0 K0 S k n en) h)).
Proof. eapply transitive with (t:=basis O T0 K0 S k n en);[unfold basis;ArithmeticFusedZeroSelection.pick|].
 unfold ArithmeticFusedFutureLiftedBudget.width,ArithmeticFusedZeroBinderBudget.data;
 eapply transitive;apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition frame s k n en z:=ArithmeticFusedFutureFrameEntries.Frame Zero (Add (ArithmeticFusedFutureFrameEntries.original_ctx s) (ArithmeticFusedFutureFrameEntries.original_target s)) (ArithmeticFusedZeroInitialFrame.log_start (worker_bound (ArithmeticFusedFutureFrameEntries.physical s)) (ArithmeticFusedFutureFrameEntries.original_ctx s) (ArithmeticFusedFutureFrameEntries.original_target s))
 k n Zero k (ArithmeticFusedFutureFrameEntries.original_ctx s) n (ArithmeticFusedFutureFrameEntries.original_target s) en (ArithmeticFusedFutureFrameEntries.duration s) (ArithmeticTypingOffsetParameters.insert_table (ArithmeticFusedFutureFrameEntries.target s)) z.
Section Mode.
Variable retained:bool.
Section Root.
Variables (G:list formula) (O T0 K0:parameters) (W:ArithmeticWorkerConstructionSetup.parameters) (maps:ArithmeticOffsetEnvironmentSetup.parameters) (a:ArithmeticFusedFutureBinderChoice.tables) (R0 Nc Rw Iw:term) (q:nat->term) (k C0 n D0 en z h:term).
Let K1:=ArithmeticWorkerConstructionSetup.source W. Let low:=ArithmeticFusedFutureSourceObserver.prefix (ArithmeticFusedFutureBinderChoice.source O) h R0 Nc q. Let S:=ArithmeticFusedFutureCommonObserver.observer low Zero Rw Iw.
Let w:=basis O T0 K0 S k n en. Let width:=ArithmeticFusedFutureLiftedBudget.width w h. Let m:=ArithmeticFusedFutureLiftedBudget.m w h. Let credit:=ArithmeticFusedFuturePhysicalAssembly.credit_limit m.
Let s:=ArithmeticFusedFutureFrameEntries.Setup O K1 W maps a R0 Nc Rw Iw q C0 D0 width m credit h.
Let v:=frame s k n en z. Let P:=ArithmeticFusedFutureFrameEntries.source s. Let Q0:=ArithmeticFusedFutureFrameEntries.target s.
Variables (mo:derives G (conditions O)) (mt:derives G (conditions T0)) (mk:derives G (conditions K0))
 (si:derives G (ArithmeticTypingOffsetSetup.conditions low)) (ms:derives G (conditions S))
 (fund:derives G (ArithmeticFusedFutureCompactChoice.funded maps W width h)) (chosen:derives G (ArithmeticFusedFutureBinderChoice.chosen O W C0 D0 width m credit h a))
 (ws:derives G (wf O k C0)) (wt:derives G (wf T0 n D0))
 (original:derives G (ArithmeticJointEnvironment.environment O K0 T0 z one k C0 n D0 en)).
Let mp:=and_left _ _ _ chosen.
Let spec:=and_right _ _ _ chosen.
Let interp:=and_left _ _ _ (and_right _ _ _ spec).
Let mq:=and_left _ _ _ interp.
Let cc:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ spec)).
Let rc:=and_right _ _ _ (and_right _ _ _ fund).
Let m1:=ArithmeticWorkerConstructionSetup.source_conditions _ _ (and_left _ _ _ (and_right _ _ _ fund)).
Let ww:derives G (Le w width):=ltac:(unfold width,ArithmeticFusedFutureLiftedBudget.width,ArithmeticFusedZeroBinderBudget.data;eapply transitive;apply ArithmeticAdditionCancellation.extend_right).
Local Ltac cheap:=unfold w,basis;ArithmeticFusedZeroSelection.pick.
Local Ltac fund_target:=eapply transitive with (t:=w);[cheap|eapply transitive;[exact ww|field cc]].
Definition initial_offsets:derives G (ArithmeticSupportedEnvironmentInitial.frame O T0 P Q0).
Proof. unfold ArithmeticSupportedEnvironmentInitial.frame;repeat first [exact mo|exact mt|exact mp|exact mq|apply ArithmeticFusedFutureSourceReserve.syntax|apply ArithmeticFusedFutureSourceReserve.normal|solve [fund_target]|apply and_intro]. Defined.
Definition compact_covers:derives G (ArithmeticFusedTerminalEnvironment.covers K0 K1).
Proof. unfold ArithmeticFusedTerminalEnvironment.covers;repeat first [solve [eapply transitive with (t:=w);[cheap|eapply transitive;[exact ww|field rc]]]|apply and_intro]. Defined.
Definition compact_env:derives G (ArithmeticJointEnvironment.environment O K1 T0 z one k C0 n D0 en).
Proof. eapply (ArithmeticFusedTerminalEnvironment.environment G O K0 K1 T0);[exact mk|exact m1|exact compact_covers|exact original]. Defined.
Definition low_wf:derives G (aux (ArithmeticFusedFutureBinderChoice.source O) Nc ArithmeticNormalizedProgram.Wf [k;C0]).
Proof. eapply (ArithmeticRelativeModelCarrier.two_model_fact G (normal_bound O) (ArithmeticFusedFutureBinderChoice.source O) (syntax_bound O) (ArithmeticFusedFutureBinderChoice.source O) (syntax_table O) R0 (normal_table O) Nc);
 [apply ArithmeticFusedFutureSourceReserve.normal|apply ArithmeticFusedFutureSourceReserve.syntax|exact (original_model _ _ mo)|exact (ArithmeticTypingOffsetSetup.source_original _ low si)|exact (normal_model _ _ mo)|exact (ArithmeticTypingOffsetSetup.source_auxiliary _ low si)|exact ws]. Defined.
Definition phys_wf:derives G (aux (ArithmeticFusedFutureBinderChoice.source O) (ArithmeticFusedFutureBinderChoice.srcn a) ArithmeticNormalizedProgram.Wf [k;C0]).
Proof. eapply (ArithmeticFusedZeroSelection.wf_at G O P);[exact mo|exact mp|apply ArithmeticFusedFutureSourceReserve.syntax|apply ArithmeticFusedFutureSourceReserve.normal|exact ws]. Defined.
Definition target_wf:derives G (aux (ArithmeticTypingOffsetParameters.src_bound Q0) (ArithmeticTypingOffsetParameters.src_aux Q0) ArithmeticNormalizedProgram.Wf [n;D0]).
Proof. eapply (ArithmeticFusedZeroSelection.wf_at G T0 Q0);[exact mt|exact mq|fund_target|fund_target|exact wt]. Defined.
Definition profile:derives G (ArithmeticFusedFutureLiftedBudget.state K1 K1 w Zero n k en).
Proof. apply ArithmeticFusedFutureLiftedBudget.initial;[cheap|cheap|cheap|field compact_env|field compact_env]. Defined.
Definition horizon:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticTypingOffsetReamount.at_amount Q0 (ArithmeticFusedFutureFrameEntries.remaining v) (ArithmeticFusedFutureFrameEntries.insertion v))).
Proof. exact mq. Defined.
Definition start:derives G (ArithmeticFusedFutureFrameEntries.start s v).
Proof.
 assert (fr:derives G (ArithmeticJointFrameSyntax.frame P Q0 K1 (ArithmeticFusedFutureBinderChoice.base O W) (ArithmeticFusedFutureBinderChoice.logarithm W C0 D0) h Zero (ArithmeticFusedFutureFrameEntries.clock v) (ArithmeticFusedFutureFrameEntries.cost v) k C0 n D0 Zero k C0 n D0)).
 { apply ArithmeticJointFrameInitial.initialize;[apply ArithmeticFusedFutureBinderChoice.numerical|apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left|exact mp|exact mq|exact phys_wf|exact target_wf]. }
 assert (lc:derives G (fact (syntax_table S) (Succ (syntax_bound S)) Context [k;C0])) by (eapply ArithmeticTypingOffsetInsertion.scope_fact;[exact si|exact (ArithmeticTypingOffsetCarrier.wf_scope _ low k C0 si low_wf)]).
 assert (ri:derives G (ArithmeticFusedFutureLiftedReplay.input S K1 K1 m k C0 n en)).
 { eapply (ArithmeticFusedFutureLiftedBudget.inputs _ S maps W K1 w h Zero);[exact fund|exact profile|apply zero|exact ms|exact m1|eapply transitive;[|exact (let y:derives G (Le (ArithmeticFusedFuturePhysicalChild.source_floor S) w):=ltac:(cheap) in y)];unfold ArithmeticFusedFuturePhysicalChild.source_floor;ArithmeticFusedZeroSelection.pick|exact lc|field compact_env|field compact_env]. }
 unfold ArithmeticFusedFutureFrameEntries.start; repeat first [exact chosen|exact si|exact ms|exact fr|exact low_wf|exact ri|
   exact (ArithmeticTypingOffsetCarrier.wf_scope _ Q0 n D0 mq target_wf)|solve [eapply transitive;[|exact ww];cheap]|
   solve [eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|apply reflexive]]|apply and_intro].
Defined.
Definition storage_for CB RB (lookup:derives G (ArithmeticFusedFutureSingleSource.room O S CB RB k C0)):derives G ((ArithmeticFusedFutureFrameEntries.stored_for retained) s v).
Proof. pose proof ((ArithmeticFusedFutureSingleSource.select_for retained) _ O S CB RB P Q0 K1 z one k C0 n D0 Zero k C0 n D0 en lookup ((ArithmeticSupportedEnvironmentInitial.initialize_for retained) _ _ _ _ _ _ _ _ _ _ _ _ _ initial_offsets compact_env)) as c;field c. Defined.
(** The actual single-substitution root has K0 = T0. Keep its original
    normal typing model when the worker observations are promoted. *)
Definition source_memory (same:K0=T0):derives G
 (ArithmeticRetainedLambdaMemory.entries O T0 Q0 K1 z n D0 Zero k C0 en).
Proof.
 pose proof original as old;rewrite same in old.
 assert (covers:derives G (ArithmeticFusedTerminalEnvironment.covers T0 K1)).
 { rewrite <-same;exact compact_covers. }
 eapply ArithmeticRetainedLambdaMemoryInitial.construct;[|exact old].
 unfold ArithmeticRetainedLambdaMemoryInitial.ready.
 apply and_intro;[exact mt|apply and_intro;[exact mq|apply and_intro;[exact m1|]]].
 apply and_intro;[exact (ArithmeticSupportedEnvironmentInitial.target_syntax _ _ _ _ _ initial_offsets)|].
 apply and_intro;[exact (ArithmeticSupportedEnvironmentInitial.target_normal _ _ _ _ _ initial_offsets)|].
 apply and_intro;[field covers|field covers].
Defined.
End Root.
End Mode.
Definition storage := storage_for false.
End ArithmeticFusedFuturePhysicalRoot.
Print Assumptions ArithmeticFusedFuturePhysicalRoot.start.
Print Assumptions ArithmeticFusedFuturePhysicalRoot.storage.
Print Assumptions ArithmeticFusedFuturePhysicalRoot.storage_for.
Print Assumptions ArithmeticFusedFuturePhysicalRoot.source_memory.
Print Assumptions ArithmeticFusedFuturePhysicalRoot.target_reserve.
Print Assumptions ArithmeticFusedFuturePhysicalRoot.target_source_reserve.
