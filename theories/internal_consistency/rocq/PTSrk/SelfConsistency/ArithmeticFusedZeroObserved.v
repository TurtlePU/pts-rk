(** Joint replacement at rank zero with all auxiliary tables constructed
    inside EA. The caller supplies only its actual input and output
    observers. A single explicit term bounds the necessary output carrier. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping
 ArithmeticFusedOffsetObserver ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax ArithmeticJointEnvironment
 ArithmeticTypedModelSyntax ArithmeticTypingOffsetLimits ArithmeticTypingOffsetLimitActions ArithmeticSupportedLiftNumerics ArithmeticSupportedLiftActions
 ArithmeticFusedWorkerRow ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameProvider
 ArithmeticFusedZeroTypedApplication ArithmeticFusedZeroReset ArithmeticFusedZeroSelection ArithmeticFusedZeroSelectionActions ArithmeticFusedZeroModelGroup.
Module ArithmeticFusedZeroObserved.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax
 ArithmeticFusedZeroFrameWitnesses.ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroModelGroup.ArithmeticFusedZeroModelGroup
 ArithmeticFusedZeroSelection.ArithmeticFusedZeroSelection ArithmeticFusedZeroSelectionActions.ArithmeticFusedZeroSelectionActions.
Definition gather G F N k C t A n D E
 (MO:derives G (ArithmeticFusedZeroReset.observation (terminal F) (destination F) N)) (MS:derives G (conditions (classes F)))
 (SS:derives G (Le (syntax_bound (classes F)) (syntax_bound N))) (SN:derives G (Le (normal_bound (classes F)) (normal_bound N)))
 (H:derives G (ArithmeticFusedZeroFrameSyntax.result F k C t A n D E)):
 derives G (ArithmeticTypedReplacementSyntax.result N N (ArithmeticFusedZeroFrameSyntax.width F) (worker_bound N) (worker_table N) Zero k C n D E t A).
Proof.
 pose (B:=ArithmeticFusedZeroFrameSyntax.width F).
 pose proof (push 2 B G _ MO) as PO;unfold raise in PO;rewrite ArithmeticFusedZeroReset.observation_ren in PO.
 pose proof (push 2 B G _ MS) as PS;unfold raise in PS;rewrite conditions_rename in PS.
 pose proof (push 2 B G _ SS) as CS. pose proof (push 2 B G _ SN) as CN.
 unfold ArithmeticFusedZeroFrameSyntax.result,ArithmeticTypedReplacementSyntax.result in *.
 eapply (ArithmeticBoundedBlockMapping.map_block 2 B);[|exact H].
 eapply (ArithmeticFusedZeroTypedApplication.move_origin _ (up_parameters 2 (classes F)) (up_parameters 2 N) (up_parameters 2 N) (up_parameters 2 N));
 [apply under;exact PS|apply under;eapply and_left;do 2 eapply and_right;exact PO|apply under;exact CS|apply under;exact CN|].
 eapply (ArithmeticFusedZeroReset.point _ _ (up_parameters 2 (terminal F)) (up_parameters 2 (destination F)));[apply under;exact PO|apply here].
Defined.
Definition term_dec (a b:term):{a=b}+{a<>b}.
Proof. decide equality;apply Nat.eq_dec. Defined.
Definition stored G W a (M:derives G (point (working W) a)) x (H:In x [a 0;a 1;a 2;a 3]):derives G (Le x (ArithmeticTypedModelSyntax.storage W)).
Proof. pose proof (and_right _ _ _ M) as B.
 destruct (term_dec x (a 0)) as [->|E];[eapply and_left;exact B|].
 destruct (term_dec x (a 1)) as [->|F];[eapply and_left;eapply and_right;exact B|].
 destruct (term_dec x (a 2)) as [->|J];[eapply and_left;do 2 eapply and_right;exact B|].
 assert (x=a 3) by (cbn [In] in H;intuition congruence);subst x;do 3 eapply and_right;exact B. Defined.
Definition table (a:nat->nat->term) i:=match i with
 |10=>a 0 0|11=>a 0 1|13=>a 1 0|14=>a 1 1|16=>a 2 0|17=>a 2 1|18=>a 2 2|19=>a 2 3
 |20=>a 1 26|21=>a 1 27|22=>a 0 26|23=>a 0 27
 |24=>a 0 2 |25=>a 0 3 |26=>a 0 4 |27=>a 0 5
 |28=>a 0 6 |29=>a 0 7 |30=>a 0 8 |31=>a 0 9
 |32=>a 0 10 |33=>a 0 11 |34=>a 0 12 |35=>a 0 13
 |36=>a 0 14 |37=>a 0 15 |38=>a 0 16 |39=>a 0 17
 |40=>a 0 18 |41=>a 0 19 |42=>a 0 20 |43=>a 0 21
 |44=>a 0 22 |45=>a 0 23 |46=>a 0 24 |47=>a 0 25
 |48=>a 1 2 |49=>a 1 3 |50=>a 1 4 |51=>a 1 5
 |52=>a 1 6 |53=>a 1 7 |54=>a 1 8 |55=>a 1 9
 |56=>a 1 10 |57=>a 1 11 |58=>a 1 12 |59=>a 1 13
 |60=>a 1 14 |61=>a 1 15 |62=>a 1 16 |63=>a 1 17
 |64=>a 1 18 |65=>a 1 19 |66=>a 1 20 |67=>a 1 21
 |68=>a 1 22 |69=>a 1 23 |70=>a 1 24 |71=>a 1 25
 |_=>Zero end.
Section UseModels.
Variables (O K N:parameters) (k C n D E L:term).
Let h:=normal_bound O.
Let W:=work O K k n E L. Let TW:=terminal_size O K k C n D E L.
Let helper:=helpers O K k C n D E L. Let digits:=data O K k C n D E L.
Let target:=target_size O K k C n D E L. Let floor:=ArithmeticSupportedLiftNumerics.floor digits h.
Definition requests:=[prefix (old O) h helper digits;prefix target h helper digits;working TW;working W].
Definition ceiling:=sum [TW;ArithmeticTypedModelSyntax.syntax_limit TW;ArithmeticTypingOffsetLimits.output target h helper floor;
 ArithmeticTypingOffsetLimits.output_aux target h helper floor;source_syntax_size O K k C n D E L;source_normal_size O K k C n D E L].
Definition room:=And (Le ceiling (worker_bound N)) (And (Le ceiling (syntax_bound N)) (Le ceiling (normal_bound N))).
Definition answer t A:=ArithmeticTypedReplacementSyntax.result N N (width O k n E) (worker_bound N) (worker_table N) Zero k C n D E t A.
Definition at_models G a e t A
 (M0:derives G (point (prefix (old O) h helper digits) (a 0))) (M1:derives G (point (prefix target h helper digits) (a 1)))
 (M2:derives G (point (working TW) (a 2))) (M3:derives G (point (working W) (a 3)))
 (MO:derives G (conditions O)) (MK:derives G (conditions K)) (MN:derives G (conditions N)) (R:derives G room)
 (BE:derives G (Le e E)) (WF:derives G (ArithmeticFusedWorkerRow.wf K n D)) (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C t A))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O k t)) (EG:derives G (ArithmeticJointEnvironment.environment O K K L Zero k C n D e)):derives G (ArithmeticTypedReplacementSyntax.result N N (width O k n E) (worker_bound N) (worker_table N) Zero k C n D e t A).
Proof.
 pose (z:=table a). pose (F:=phase O K k C n D E L z).
 pose proof (and_left _ _ _ M0) as P. pose proof (and_right _ _ _ M0) as S.
 pose proof (and_left _ _ _ M1) as Q. pose proof (and_right _ _ _ M1) as T.
 pose proof (ArithmeticTypedModelSyntax.ready _ _ _ _ _ _ (and_left _ _ _ M2)) as U.
 pose proof (and_left _ _ _ R) as CW. pose proof (and_left _ _ _ (and_right _ _ _ R)) as CS. pose proof (and_right _ _ _ (and_right _ _ _ R)) as CN.
 apply (gather G F N k C t A n D e).
 - apply and_intro;[exact U|apply and_intro;[exact T|apply and_intro;[exact MN|]]].
   apply and_intro;[eapply transitive;[|exact CS];unfold ceiling;pick|].
   apply and_intro;[eapply transitive;[|exact CW];unfold ceiling;pick|].
   apply and_intro;[eapply transitive;[|exact CS];unfold ceiling;pick|eapply transitive;[|exact CN];unfold ceiling;pick].
 - exact S.
 - eapply transitive;[|exact CS];unfold ceiling;pick.
 - eapply transitive;[|exact CN];unfold ceiling;pick.
 - eapply (selected_within O K k C n D E L G z MO P Q S U T e t A ((a 3) 0) ((a 3) 1) ((a 3) 2) ((a 3) 3));
   [exact MK|exact WF|eapply and_left;exact M3|intros x HX;exact (stored _ _ _ M3 x HX)|exact BE|exact TY|exact NF|exact EG].
Defined.
End UseModels.
Lemma ceiling_ren O K k C n D E L f:rename_term f (ceiling O K k C n D E L)=
 ceiling (rename_parameters f O) (rename_parameters f K) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f L).
Proof. unfold ceiling;cbn [sum fold_right rename_term];
 rewrite ArithmeticTypedModelSyntax.syntax_limit_rename,ArithmeticTypingOffsetLimitActions.output_rename,ArithmeticTypingOffsetLimitActions.output_aux_rename,
 ArithmeticSupportedLiftActions.floor_rename,source_syntax_size_ren,source_normal_size_ren,terminal_size_ren,target_size_ren,helpers_ren,data_ren;reflexivity. Qed.
Lemma room_ren O K N k C n D E L f:rename_formula f (room O K N k C n D E L)=room (rename_parameters f O) (rename_parameters f K) (rename_parameters f N)
 (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f L).
Proof. unfold room;cbn [rename_formula];rewrite ceiling_ren;reflexivity. Qed.
Lemma answer_ren O N k C n D E t A f:rename_formula f (answer O N k C n D E t A)=answer (rename_parameters f O) (rename_parameters f N)
 (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f t) (rename_term f A).
Proof. unfold answer;rewrite ArithmeticTypedReplacementSyntax.result_rename,width_ren;reflexivity. Qed.
Definition within G O K N k C n D E L e t A (MO:derives G (conditions O)) (MK:derives G (conditions K)) (MN:derives G (conditions N))
 (BE:derives G (Le e E)) (R:derives G (room O K N k C n D E L)) (WF:derives G (ArithmeticFusedWorkerRow.wf K n D))
 (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C t A)) (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O k t))
 (EG:derives G (ArithmeticJointEnvironment.environment O K K L Zero k C n D e)):derives G (ArithmeticTypedReplacementSyntax.result N N (width O k n E) (worker_bound N) (worker_table N) Zero k C n D e t A).
Proof.
 pose (rs:=requests O K k C n D E L).
 eapply (group 4 rs);[cbn;lia| |].
 - intros [|[|[|[|i]]]] r H;cbn [rs requests nth_error] in H;inversion H;subst;cbn [allowed].
   + unfold old;pick.
   + unfold target_size;pick.
   + apply eq_reflexivity.
   + apply eq_reflexivity.
   + destruct i;discriminate.

 - intros J f mv a B.
   pose proof (B 0 _ eq_refl) as MP;pose proof (B 1 _ eq_refl) as MQ;pose proof (B 2 _ eq_refl) as MT;pose proof (B 3 _ eq_refl) as MW.
   cbn [rs requests nth_error renamed] in MP,MQ,MT,MW.
   rewrite old_ren,helpers_ren,data_ren in MP;rewrite target_size_ren,helpers_ren,data_ren in MQ;rewrite terminal_size_ren in MT;rewrite work_ren in MW.
   rewrite ArithmeticTypedReplacementSyntax.result_rename,width_ren.
   apply (at_models (rename_parameters f O) (rename_parameters f K) (rename_parameters f N) (rename_term f k) (rename_term f C)
    (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f L) J a (rename_term f e) _ _ MP MQ MT MW).
   + rewrite <-conditions_rename;apply mv,MO.
   + rewrite <-conditions_rename;apply mv,MK.
   + rewrite <-conditions_rename;apply mv,MN.
   + rewrite <-room_ren;apply mv,R.
   + exact (mv _ BE).
   + pose proof (mv _ WF) as H;unfold ArithmeticFusedWorkerRow.wf in H;rewrite ArithmeticCheckerFacts.fact_rename in H;exact H.
   + rewrite <-ArithmeticTypedEnvironmentSyntax.typing_rename;apply mv,TY.
   + rewrite <-ArithmeticHereditaryNormalSyntax.normal_rename;apply mv,NF.
   + pose proof (mv _ EG) as H;rewrite ArithmeticJointEnvironment.environment_rename in H;exact H.
Defined.
Definition run G O K N k C n D E L t A (MO:derives G (conditions O)) (MK:derives G (conditions K)) (MN:derives G (conditions N))
 (R:derives G (room O K N k C n D E L)) (WF:derives G (ArithmeticFusedWorkerRow.wf K n D))
 (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C t A)) (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O k t))
 (EG:derives G (ArithmeticJointEnvironment.environment O K K L Zero k C n D E)):derives G (answer O N k C n D E t A).
Proof. exact (within G O K N k C n D E L E t A MO MK MN (reflexive G E) R WF TY NF EG). Defined.
End ArithmeticFusedZeroObserved.
Print Assumptions ArithmeticFusedZeroObserved.run.
