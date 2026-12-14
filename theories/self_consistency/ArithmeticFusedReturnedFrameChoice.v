(** Select the ordinary rank-zero frame and its observer before inspecting any
    term or how an earlier application returned its value. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetParameters ArithmeticHereditaryNormalSetup ArithmeticTypedModelSyntax ArithmeticJointEnvironment ArithmeticFusedWorkerRow
 ArithmeticFusedTerminalEnvironment ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroInitialFrame
 ArithmeticFusedZeroSelection ArithmeticFusedZeroSelectionActions ArithmeticFusedZeroObserved ArithmeticFusedZeroModelGroup
 ArithmeticFusedZeroFrameWitnesses ArithmeticCheckerFacts ArithmeticFusedReturnedOrigin ArithmeticFusedZeroReset ArithmeticTypingOffsetLimits ArithmeticSupportedLiftNumerics ArithmeticFusedZeroBinderBudget.
Module ArithmeticFusedReturnedFrameChoice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameProvider.ArithmeticFusedZeroFrameProvider.
Module A:=ArithmeticFusedZeroSelection.ArithmeticFusedZeroSelection.
Module Obs:=ArithmeticFusedZeroObserved.ArithmeticFusedZeroObserved.
Module Group:=ArithmeticFusedZeroModelGroup.ArithmeticFusedZeroModelGroup.
Local Abbreviation point:=ArithmeticTypedModelSyntax.point.
Local Abbreviation K0:=ArithmeticTypedModelSyntax.instance.
Local Abbreviation env:=ArithmeticJointEnvironment.environment.
Local Abbreviation wf:=ArithmeticFusedWorkerRow.wf.
Local Abbreviation record:=ArithmeticFusedReturnedOrigin.frame.
Local Abbreviation fields:=ArithmeticFusedZeroInitialFrame.fields.
Section Tables.
Variables (G:list formula) (O K:parameters) (k C n D cap L:term) (z:nat->term).
Let w:=A.values O K k C n D cap L z. Let S:=A.class_observer O K k C n D cap L z.
Let F:=layout O S w. Let W:=A.work O K k n cap L.
Variables (MO:derives G (conditions O)) (MK:derives G (conditions K)) (PP:derives G (ArithmeticTypingOffsetSetup.conditions (source_offset w)))
 (PQ:derives G (ArithmeticTypingOffsetSetup.conditions (target_offset w))) (MS:derives G (conditions S)) (MT:derives G (conditions (terminal F))) (MQ:derives G (conditions (destination F))).
Definition selected e R V J I (WK:derives G (wf K n D)) (WO:derives G (wf O k C))
 (W0:derives G (point W R V J I)) (storage:forall y,In y [R;V;J;I]->derives G (Le y (ArithmeticTypedModelSyntax.storage W)))
 (be:derives G (Le e cap)) (EG:derives G (env O K K L Zero k C n D e)):record G O S w (fields (K0 W R V J I) C L n D e) k C.
Proof.
 pose (m:=A.ready_phase O K k C n D cap L G z MO PP PQ MS MT MQ).
 pose (h:=A.supplied_phase O K k C n D cap L G z MO PP PQ MK WO WK).
 pose (v:=fields (K0 W R V J I) C L n D e).
 assert (st:derives G (state F v k C)).
 { eapply (ArithmeticFusedZeroInitialFrame.initial G O S K w m h W R V J I L e).
   - exact MK.
   - change (derives G (Le (syntax_bound K) (A.target_size O K k C n D cap L)));unfold A.target_size;A.pick.
   - change (derives G (Le (normal_bound K) (A.target_size O K k C n D cap L)));unfold A.target_size;A.pick.
   - exact W0.
   - apply reflexive.
   - apply ArithmeticDigitBounds.extend_left.
   - change (derives G (Le (ArithmeticFusedZeroBinderBudget.seed (A.entry O k n cap) (normal_bound O)) W));unfold W,A.work;A.pick.
   - change (derives G (Le k (A.entry O k n cap)));unfold A.entry;A.pick.
   - change (derives G (Le n (A.entry O k n cap)));unfold A.entry;A.pick.
   - eapply transitive;[exact be|change (derives G (Le cap (A.entry O k n cap)));unfold A.entry;A.pick].
   - change (derives G (Le L W));unfold W,A.work;A.pick.
   - eapply (ArithmeticFusedTerminalEnvironment.environment G O K _ K);[exact MK|exact (ArithmeticTypedModelSyntax.ready _ _ _ _ _ _ W0)|apply A.covering|exact EG]. }
 constructor;[exact m|exact h| |exact st].
 apply (ArithmeticFusedZeroInitialFrame.bounded_fields G O S w h v k C st).
 intros i lo hi;assert (mem:In (v i) [R;V;J;I]) by (destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];try lia;cbn [In v fields K0];auto).
 eapply transitive;[exact (storage _ mem)|change (derives G (Le (ArithmeticTypedModelSyntax.storage W) (A.box O K k C n D cap L)));unfold A.box;A.pick].
Qed.
End Tables.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation rn:=rename_term.
Definition input O K J k C n D cap L e:=And (conditions O)(And (conditions K)(And (conditions J)(And (Obs.room O K J k C n D cap L)
 (And (wf O k C)(And (wf K n D)(And (Le e cap)(env O K K L Zero k C n D e))))))).
Lemma input_ren O K J k C n D cap L e f:rename_formula f (input O K J k C n D cap L e)=
 input (rename_parameters f O)(rename_parameters f K)(rename_parameters f J)(rn f k)(rn f C)(rn f n)(rn f D)(rn f cap)(rn f L)(rn f e).
Proof. unfold input,wf;cbn [rename_formula];rewrite !conditions_rename,Obs.room_ren,!ArithmeticCheckerFacts.fact_rename,ArithmeticJointEnvironment.environment_rename;reflexivity. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Definition use_at G O K J k C n D cap L e (a:nat->nat->term) X
 (M:derives G (input O K J k C n D cap L e))
 (M0:derives G (Group.point (Group.prefix (A.old O)(normal_bound O)(A.helpers O K k C n D cap L)(A.data O K k C n D cap L))(a 0)))
 (M1:derives G (Group.point (Group.prefix (A.target_size O K k C n D cap L)(normal_bound O)(A.helpers O K k C n D cap L)(A.data O K k C n D cap L))(a 1)))
 (M2:derives G (Group.point (Group.working (A.terminal_size O K k C n D cap L))(a 2)))
 (M3:derives G (Group.point (Group.working (A.work O K k n cap L))(a 3)))
 (go:forall S w K0,record G O S w (fields K0 C L n D e) k C->
 derives G (ArithmeticFusedZeroReset.observation (terminal (layout O S w))(destination (layout O S w)) J)->derives G X):derives G X.
Proof.
 pose (z:=Obs.table a). pose (F:=A.phase O K k C n D cap L z).
 pose proof (and_left _ _ _ M0) as P. pose proof (and_right _ _ _ M0) as S.
 pose proof (and_left _ _ _ M1) as Q. pose proof (and_right _ _ _ M1) as T.
 pose proof (ArithmeticTypedModelSyntax.ready _ _ _ _ _ _ (and_left _ _ _ M2)) as U.
 assert (R:derives G (Obs.room O K J k C n D cap L)) by (get M).
 pose proof (and_left _ _ _ R) as CW;pose proof (and_left _ _ _ (and_right _ _ _ R)) as CS;pose proof (and_right _ _ _ (and_right _ _ _ R)) as CN.
 eapply (go (A.class_observer O K k C n D cap L z) (A.values O K k C n D cap L z)
 (K0 (A.work O K k n cap L) (a 3 0) (a 3 1)(a 3 2)(a 3 3))).
 - eapply (selected G O K k C n D cap L z);first [exact P|exact Q|exact S|exact U|exact T|get M|eapply and_left;exact M3|
   intros y hy;exact (Obs.stored _ _ _ M3 y hy)].
 - apply and_intro;[exact U|apply and_intro;[exact T|apply and_intro;[get M|]]].
   apply and_intro;[eapply transitive;[|exact CS];unfold Obs.ceiling;A.pick|].
   apply and_intro;[eapply transitive;[|exact CW];unfold Obs.ceiling;A.pick|].
   apply and_intro;[eapply transitive;[|exact CS];unfold Obs.ceiling;A.pick|eapply transitive;[|exact CN];unfold Obs.ceiling;A.pick].
Qed.
Theorem choose G O K J k C n D cap L e X (M:derives G (input O K J k C n D cap L e))
 (go:forall K' f,move G K' f->forall S w root,
 record K' (rename_parameters f O) S w (fields root (rn f C)(rn f L)(rn f n)(rn f D)(rn f e))(rn f k)(rn f C)->
 derives K' (ArithmeticFusedZeroReset.observation (terminal (layout (rename_parameters f O) S w))(destination (layout (rename_parameters f O) S w))(rename_parameters f J))->
 derives K' (rename_formula f X)):derives G X.
Proof.
 pose (rs:=Obs.requests O K k C n D cap L).
 eapply (Group.group 4 rs);[cbn;lia| |].
 - intros [|[|[|[|i]]]] r H;cbn [rs Obs.requests nth_error] in H;inversion H;subst;cbn [Group.allowed].
   + unfold A.old;A.pick.
   + unfold A.target_size;A.pick.
   + apply eq_reflexivity.
   + apply eq_reflexivity.
   + destruct i;discriminate.
 - intros G' f mv a B.
   pose proof (B 0 _ eq_refl) as MP;pose proof (B 1 _ eq_refl) as MQ;pose proof (B 2 _ eq_refl) as MT;pose proof (B 3 _ eq_refl) as MW.
   cbn [rs Obs.requests nth_error Group.renamed] in MP,MQ,MT,MW.
   rewrite ArithmeticFusedZeroSelectionActions.old_ren,ArithmeticFusedZeroSelectionActions.helpers_ren,ArithmeticFusedZeroSelectionActions.data_ren in MP.
   rewrite ArithmeticFusedZeroSelectionActions.target_size_ren,ArithmeticFusedZeroSelectionActions.helpers_ren,ArithmeticFusedZeroSelectionActions.data_ren in MQ.
   rewrite ArithmeticFusedZeroSelectionActions.terminal_size_ren in MT;rewrite ArithmeticFusedZeroSelectionActions.work_ren in MW.
   eapply (use_at G' (rename_parameters f O)(rename_parameters f K)(rename_parameters f J)(rn f k)(rn f C)(rn f n)(rn f D)(rn f cap)(rn f L)(rn f e) a).
   + rewrite <-input_ren;exact (mv _ M).
   + exact MP.
   + exact MQ.
   + exact MT.
   + exact MW.
   + exact (go _ _ mv).
Qed.
End ArithmeticFusedReturnedFrameChoice.
Print Assumptions ArithmeticFusedReturnedFrameChoice.selected.
Print Assumptions ArithmeticFusedReturnedFrameChoice.choose.
