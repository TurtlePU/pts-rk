(** A fresh capture retains the shape of every entry of its actual mapped
    identity. This fact can be read at any prepared physical window. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import
 ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryProgram ArithmeticTypedEnvironmentSyntax ArithmeticDiscreteOrder ArithmeticWorkerConstructionSetup
 ArithmeticVariableEnvironmentProgram ArithmeticWorkerBodyParallelHead ArithmeticFusedCapturedSlots
 ArithmeticFusedFutureOffsetEntries ArithmeticFusedFutureOffsetVariables ArithmeticOffsetEnvironmentBridge
 ArithmeticOffsetIdentityEntry ArithmeticOffsetIdentityEnvironment ArithmeticFusedSpineDuplicate
 ArithmeticIdentityReplaceOperations ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureGuardedFrame
 ArithmeticFusedGradedLookup ArithmeticFusedFutureGuardedWorld ArithmeticFusedCapturedMemory ArithmeticFusedCapturedNumerics ArithmeticArgumentPruning
 ArithmeticWitnessAssignments ArithmeticFusedClosureEnvironment ArithmeticFusedClosureBudget ArithmeticFusedZeroSelection
 ArithmeticTypingOffsetParameters ArithmeticBoundedBlockMapping ArithmeticEquality ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedAtomicAppendBudget ArithmeticFusedClosureIndex ArithmeticFusedClosureStart ArithmeticTypingOffsetReamount
 ArithmeticHereditaryNormalSyntax.
Module ArithmeticFusedCapturedSlotOrigin.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation K0:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation shape:=ArithmeticWorkerBodyParallelHead.variable.
Local Abbreviation off:=ArithmeticTypingOffsetParameters.up_parameters.
Local Abbreviation pr:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation sb:=subst_term.
Local Abbreviation rn:=rename_term.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].

Definition variables K E:=alls 2 (worker_bound K) (Imp (get (up_parameters 2 K) (up 2 E) (Var 1) (Var 0)) (shape (Var 0))).
Lemma variables_ren K E f:rename_formula f (variables K E)=variables (rename_parameters f K) (rn f E).
Proof. unfold variables;rewrite ArithmeticBoundedClauseSyntax.all_block_rename;cbn [rename_formula];
 rewrite get_rename,ArithmeticWorkerBodyParallelHead.variable_rename,up_parameters_rename,ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma variables_sub K E f:subst_formula f (variables K E)=variables (subst_parameters f K) (sb f E).
Proof. unfold variables;rewrite ArithmeticUniversalBlocks.block_subst;cbn [subst_formula];
 rewrite get_subst,ArithmeticFusedCapturedSlots.Listed.shape_sub,up_parameters_subst,ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma variables_bounded K E:bounded (variables K E).
Proof. apply alls_bounded,bounded_imp;[apply get_bounded|apply bounded_ex;constructor]. Qed.
Definition lookup G K E i x (all:derives G (variables K E)) (entry:derives G (get K E i x)):derives G (shape x).
Proof.
 pose (a:=fun j=>match j with 0=>x|_=>i end).
 assert (within:forall j,j<2->derives G (Le (a j) (worker_bound K))).
 { intros [|[|j]] hj;try lia;apply ArithmeticDiscreteOrder.reflects;
   first [exact (field_bound G _ _ _ [E;i;x] 2 entry)|exact (field_bound G _ _ _ [E;i;x] 1 entry)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 2 G (worker_bound K) _ a within all) as selected.
 cbn [subst_formula] in selected;rewrite get_subst,ArithmeticFusedCapturedSlots.Listed.shape_sub,parameters_assign,
 ArithmeticLocalAssignments.assign_up in selected;exact (imp_elim _ _ _ selected entry).
Defined.

Definition listed G K L T i E
 (m:derives G (ArithmeticVariableEnvironmentProgram.model L (syntax_table K) (Succ (syntax_bound K)) T (Succ L)))
 (wk:derives G (conditions K))
 (at_i:derives G (ArithmeticVariableEnvironmentProgram.fact T (Succ L) i E)):
 derives G (variables K E).
Proof.
 pose proof (push 2 (worker_bound K) G _ m) as pm;unfold raise in pm;rewrite ArithmeticVariableEnvironmentProgram.model_rename in pm.
 pose proof (push 2 (worker_bound K) G _ (worker_model G K wk)) as pw;unfold raise in pw;rewrite ArithmeticHereditaryFacts.model_rename in pw.
 pose proof (push 2 (worker_bound K) G _ at_i) as pv;unfold raise in pv;rewrite ArithmeticVariableEnvironmentProgram.fact_rename in pv.
 apply introduce,imp_intro.
 eapply (ArithmeticFusedCapturedSlots.Listed.lookup _ (up 2 (syntax_bound K)) (up 2 (worker_bound K)) (up 2 L)
   (up 2 (syntax_table K)) (up 2 T) (up 2 (worker_table K)) (up 2 E) (up 2 i) (Var 1) (Var 0));
 [apply under;exact pm|apply under;exact pw|apply under;exact pv|apply here].
Defined.

Definition listed_map G P d F (ready:derives G (ArithmeticFusedFutureOffsetVariables.seed P))
 (height:derives G (Le d (ArithmeticFusedFutureOffsetEntries.height P)))
 (mapped:derives G (ArithmeticOffsetEnvironmentBridge.output (ArithmeticFusedFutureOffsetEntries.maps P)
   d (ArithmeticFusedFutureOffsetEntries.depth P) (ArithmeticFusedFutureOffsetEntries.arity P) (ArithmeticFusedFutureOffsetEntries.env P) F)):
 derives G (variables (K0 (ArithmeticFusedFutureOffsetEntries.work P)) F).
Proof.
 pose (K:=K0 (ArithmeticFusedFutureOffsetEntries.work P)).
 pose (lim:=ArithmeticFusedFutureOffsetVariables.limit P).
 pose proof (renaming _ _ Datatypes.S ready) as rr;rewrite ArithmeticFusedFutureOffsetVariables.seed_ren in rr.
 pose proof (renaming _ _ Datatypes.S height) as hh.
 pose proof (renaming _ _ Datatypes.S mapped) as mm;rewrite ArithmeticOffsetEnvironmentBridge.output_rename in mm.
 eapply ex_elim;[exact (ArithmeticVariableEnvironmentProgram.exists_model G lim (syntax_table K) (Succ (syntax_bound K)) (Succ lim))|].
 pose (P':=ArithmeticFusedFutureOffsetEntries.ren Datatypes.S P).
 unfold shift_formula;rewrite variables_ren.
 match goal with |-derives ?J _=>assert (mv:derives J (ArithmeticFusedFutureOffsetVariables.model P' (Var 0))) end.
 { unfold ArithmeticFusedFutureOffsetVariables.model,P';rewrite <-ArithmeticFusedFutureOffsetVariables.limit_ren;eapply and_right;apply here. }
 match goal with |-derives ?J _=>assert (start':derives J (ArithmeticFusedFutureOffsetVariables.start P' (Var 0))) end.
 { eapply ArithmeticFusedFutureOffsetVariables.assemble;[apply under;exact rr|exact mv]. }
 eapply (listed _ (K0 (ArithmeticFusedFutureOffsetEntries.work P')) (ArithmeticFusedFutureOffsetVariables.limit P') (Var 0) (shift_term d) (shift_term F)).
 - exact mv.
 - apply ArithmeticWorkerConstructionSetup.source_conditions;field (and_left _ _ _ start').
 - eapply ArithmeticFusedFutureOffsetVariables.at_depth;[exact start'|apply under;exact hh|apply under;exact mm].
Defined.

Definition mapped G O I W L P J m h n C E t T d D F
 (capture:derives G (ArithmeticOffsetIdentityEnvironment.current O I W L P J m h n C E t T d D F)):
 derives G (variables (K0 W) F).
Proof.
 pose (p:=ArithmeticOffsetIdentityEntry.frame W L P J m h n E Zero Zero Zero).
 pose proof (and_left _ _ _ capture) as common.
 assert (ready:derives G (ArithmeticFusedFutureOffsetEntries.ready p)) by (field common).
 assert (original:derives G (ArithmeticFusedSpineDuplicate.identity_origin I (K0 W))) by (field common).
 pose proof (ArithmeticOffsetIdentityEnvironment.root_scope_normal G O I W L P J m h n C E t T common) as scoped.
 eapply (listed_map G p d F);[|field capture|field capture].
 unfold ArithmeticFusedFutureOffsetVariables.seed;do 3 (apply and_intro;[first [field ready|field scoped]|]).
 eapply (ArithmeticFusedSpineDuplicate.old_fact _ I (K0 W) ArithmeticHereditaryProgram.Identity);[exact original|].
 eapply ArithmeticIdentityReplaceOperations.source_fact;[field original|field common].
Defined.

Definition slots G s v seed g E (started:derives G (start s v))
 (current:derives G (ArithmeticFusedGradedLookup.state (target s) seed g (depth v) (context v)))
 (images:derives G (variables (K0 (worker s)) E)):
 derives G (ArithmeticFusedCapturedSlots.slots (K0 (worker s)) (interpretation s)
  (ArithmeticFusedFutureGuardedFrame.worlds s v) seed g (depth v) (context v) E).
Proof.
 pose (b:=ArithmeticFusedCapturedSlots.box (K0 (worker s)) (interpretation s)).
 pose proof (push 3 b G _ started) as hh;unfold raise in hh;rewrite start_ren in hh.
 pose proof (push 3 b G _ current) as cc;unfold raise in cc;rewrite ArithmeticFusedGradedLookup.state_ren,target_ren in cc.
 pose proof (push 3 b G _ images) as ii;unfold raise in ii;rewrite variables_ren in ii.
 pose (f:=fun i=>3+i);pose (s':=move_setup f s);pose (v':=move_frame f v).
 unfold ArithmeticFusedCapturedSlots.slots;apply introduce,imp_intro,imp_intro.
 change (ArithmeticFusedFutureGuardedWorld.up0 3 (ArithmeticFusedFutureGuardedFrame.worlds s v)) with
  (ArithmeticFusedFutureGuardedWorld.ren f (ArithmeticFusedFutureGuardedFrame.worlds s v)).
 rewrite ArithmeticFusedFutureGuardedFrame.worlds_ren.
 eapply (ArithmeticFusedCapturedSlots.rigid _ s' v' (up 3 seed) (up 3 g));
 [do 2 apply under;exact hh|do 2 apply under;exact cc| |unfold s';rewrite <-interp_ren;apply here].
 eapply (lookup _ (K0 (worker s')) (up 3 E) (Var 2) (Var 1));[do 2 apply under;exact ii|apply under,here].
Defined.

Local Abbreviation origin_box:=ArithmeticFusedCapturedMemory.origin_box.
Definition origin_point O K P Q m tick n D u V q k C E t B:=And
 (ArithmeticFusedCapturedMemory.origin_point O K P Q m tick n D u V q k C E t B) (variables K E).
Definition origin O K P Q m tick n D u V:=exists_block 6 (origin_box O m)
 (origin_point (up_parameters 6 O) (up_parameters 6 K)
 (ArithmeticTypingOffsetParameters.up_parameters 6 P) (ArithmeticTypingOffsetParameters.up_parameters 6 Q)
 (up 6 m) (up 6 tick) (up 6 n) (up 6 D) (up 6 u) (up 6 V)
 (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma origin_point_ren O K P Q m tick n D u V q k C E t B f:rename_formula f (origin_point O K P Q m tick n D u V q k C E t B)=origin_point (rename_parameters f O) (rename_parameters f K) (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q) (rename_term f m) (rename_term f tick) (rename_term f n) (rename_term f D) (rename_term f u) (rename_term f V) (rename_term f q) (rename_term f k) (rename_term f C) (rename_term f E) (rename_term f t) (rename_term f B).
Proof. unfold origin_point;cbn [rename_formula];rewrite ArithmeticFusedCapturedMemory.origin_point_ren,variables_ren;reflexivity. Qed.
Lemma origin_ren O K P Q m tick n D u V f:rename_formula f (origin O K P Q m tick n D u V)=origin (rename_parameters f O) (rename_parameters f K) (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q) (rename_term f m) (rename_term f tick) (rename_term f n) (rename_term f D) (rename_term f u) (rename_term f V).
Proof. unfold origin;rewrite ArithmeticBoundedClauseSyntax.block_rename,ArithmeticFusedCapturedMemory.origin_box_ren,origin_point_ren,!up_parameters_rename,!ArithmeticTypingOffsetParameters.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma origin_point_sub O K P Q m tick n D u V q k C E t B f:subst_formula f (origin_point O K P Q m tick n D u V q k C E t B)=origin_point (subst_parameters f O) (subst_parameters f K) (ArithmeticTypingOffsetParameters.subst_parameters f P) (ArithmeticTypingOffsetParameters.subst_parameters f Q) (subst_term f m) (subst_term f tick) (subst_term f n) (subst_term f D) (subst_term f u) (subst_term f V) (subst_term f q) (subst_term f k) (subst_term f C) (subst_term f E) (subst_term f t) (subst_term f B).
Proof. unfold origin_point;cbn [subst_formula];rewrite ArithmeticFusedCapturedMemory.origin_point_sub,variables_sub;reflexivity. Qed.
Lemma origin_sub O K P Q m tick n D u V f:subst_formula f (origin O K P Q m tick n D u V)=origin (subst_parameters f O) (subst_parameters f K) (ArithmeticTypingOffsetParameters.subst_parameters f P) (ArithmeticTypingOffsetParameters.subst_parameters f Q) (subst_term f m) (subst_term f tick) (subst_term f n) (subst_term f D) (subst_term f u) (subst_term f V).
Proof. unfold origin;rewrite ArithmeticGroundHornSyntax.block_subst,ArithmeticFusedCapturedMemory.origin_box_sub,origin_point_sub,!up_parameters_subst,!ArithmeticTypingOffsetParameters.up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma origin_point_bounded O K P Q m tick n D u V q k C E t B:bounded (origin_point O K P Q m tick n D u V q k C E t B).
Proof. apply bounded_and;[apply ArithmeticFusedCapturedMemory.origin_point_bounded|apply variables_bounded]. Qed.
Lemma origin_bounded O K P Q m tick n D u V:bounded (origin O K P Q m tick n D u V).
Proof. apply exists_bounded,origin_point_bounded. Qed.
Definition origin_depth G O K P Q m tick n n' D u V (EQ:derives G (Eq n n'))
 (H:derives G (origin O K P Q m tick n D u V)):
 derives G (origin O K P Q m tick n' D u V).
Proof.
 pose proof (eq_subst G n n' (origin (rename_parameters Datatypes.S O) (rename_parameters Datatypes.S K)
 (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S Q)
 (shift_term m) (shift_term tick) (Var 0) (shift_term D) (shift_term u) (shift_term V))) as E.
 unfold inst in E;rewrite !origin_sub,!parameters_inst,!ArithmeticTypingOffsetParameters.parameters_inst,!ArithmeticEquality.instantiate_shift_term in E;
 cbn [subst_term replace_zero] in E;exact (E EQ H).
Defined.
Definition values (q k C E t B:term) j:=match j with 0=>B|1=>t|2=>E|3=>C|4=>k|_=>q end.

(** Attach an additional bounded property to the same six witnesses as
    the original closure. Initial images and extended slots share the
    original bounds for the environment, body and classifier. *)
Definition pack G O K P Q m tick n D u V q k C E t B (extra:formula)
 (base:derives G (ArithmeticFusedCapturedMemory.origin_point O K P Q m tick n D u V q k C E t B))
 (h:derives G (subst_formula (ArithmeticLocalAssignments.assign 6 (values q k C E t B)) extra)):
 derives G (exists_block 6 (origin_box O m) (And
  (ArithmeticFusedCapturedMemory.origin_point (up_parameters 6 O) (up_parameters 6 K) (off 6 P) (off 6 Q)
   (up 6 m) (up 6 tick) (up 6 n) (up 6 D) (up 6 u) (up 6 V) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))
  extra)).
Proof.
 assert (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C t B)) by (field base).
 assert (HE:derives G (ArithmeticFusedClosureEnvironment.enveloped O P Q K m q k C n D E)) by (field base).
 pose proof (and_left _ _ _ base) as BQ.
 pose proof (ArithmeticFusedClosureBudget.bound G m q E BQ (and_left _ _ _ (and_left _ _ _ HE))) as BE.
 assert (BF:forall j,derives G (Le (nth j [k;C;t;B] Zero) (origin_box O m))).
 { intro j;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ [k;C;t;B] j TY)|].
   unfold origin_box,ArithmeticFusedCapturedMemory.origin_box;ArithmeticFusedZeroSelection.pick. }
 eapply (ArithmeticWitnessAssignments.witnesses G 6 (origin_box O m) _ (values q k C E t B)).
 - intros [|[|[|[|[|[|j]]]]]] hj;try lia;unfold values;
   first [exact (BF 0)|exact (BF 1)|exact (BF 2)|exact (BF 3)|
   solve [eapply transitive;[exact BE|unfold origin_box,ArithmeticFusedCapturedMemory.origin_box;ArithmeticFusedZeroSelection.pick]]|
   solve [eapply transitive;[exact BQ|unfold origin_box,ArithmeticFusedCapturedMemory.origin_box;ArithmeticFusedZeroSelection.pick]]].
 - cbn [subst_formula];apply and_intro;[|exact h]. rewrite ArithmeticFusedCapturedMemory.origin_point_sub,
     !parameters_assign,!ArithmeticTypingOffsetParameters.parameters_assign,!ArithmeticLocalAssignments.assign_up;exact base.
Defined.
Definition origin_intro G O K P Q m tick n D u V q k C E t B
 (h:derives G (origin_point O K P Q m tick n D u V q k C E t B)):
 derives G (origin O K P Q m tick n D u V).
Proof.
 eapply (pack G O K P Q m tick n D u V q k C E t B);[eapply and_left;exact h|].
 rewrite variables_sub,parameters_assign;eapply and_right;exact h.
Defined.
Definition origin_from_start G O S Q W m tick k C t B d D u V E a IT
 (MK:derives G (conditions (ArithmeticWorkerConstructionSetup.source W)))
 (HA:derives G (Le a (ArithmeticTypingOffsetParameters.amount Q))) (BQ:derives G (Le k m))
 (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C t B))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O k t))
 (LAM:derives G (ArithmeticTypedEnvironmentSyntax.lambda t))
 (H:derives G (ArithmeticFusedClosureStart.point O S Q W m k C t B d D u V E))
 (images:derives G (variables (K0 W) E)):
 derives G (origin O (ArithmeticWorkerConstructionSetup.source W) S
 (ArithmeticTypingOffsetReamount.at_amount Q a IT) m tick (Add k d) D u V).
Proof.
 eapply (origin_intro G O (ArithmeticWorkerConstructionSetup.source W) S
 (ArithmeticTypingOffsetReamount.at_amount Q a IT) m tick (Add k d) D u V k k C E t B).
 apply and_intro;[|exact images].
 apply and_intro;[exact BQ|apply and_intro;[apply ArithmeticFusedClosureIndex.live_initial|]].
 apply and_intro;[exact (ArithmeticFusedClosureEnvironment.enveloped_from_start G O S Q W m k C t B d D u V E a IT MK HA H)|].
 apply and_intro;[exact TY|apply and_intro;[exact NF|apply and_intro;[exact LAM|apply and_intro;field H]]].
Defined.

Definition forget G O K P Q m tick n D u V (stored:derives G (origin O K P Q m tick n D u V)):
 derives G (ArithmeticFusedCapturedMemory.origin O K P Q m tick n D u V).
Proof. eapply ArithmeticBoundedBlockMapping.map_block;[eapply and_left;apply here|exact stored]. Defined.
End ArithmeticFusedCapturedSlotOrigin.
Print Assumptions ArithmeticFusedCapturedSlotOrigin.mapped.
Print Assumptions ArithmeticFusedCapturedSlotOrigin.slots.
Print Assumptions ArithmeticFusedCapturedSlotOrigin.forget.
