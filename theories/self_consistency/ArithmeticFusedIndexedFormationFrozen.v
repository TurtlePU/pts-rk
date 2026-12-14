(** Keep one terminal worker throughout a structural binder descent.
    Original declaration lookup and source classifier observation need
    not use the same finite table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticJointEnvironment ArithmeticCheckerFacts ArithmeticFusedSpineImages
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameActions ArithmeticFusedZeroFrameLeaves
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroVariable.
Module ArithmeticFusedIndexedFormationFrozen.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module F:=ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax.
Module M:=ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves.
Module V:=ArithmeticFusedZeroFrameWitnesses.ArithmeticFusedZeroFrameWitnesses.
Module J:=ArithmeticJointEnvironment.ArithmeticJointEnvironment.
Local Abbreviation rn:=rename_term.
Definition point O S N Q k C n D E i A:=Imp (Le (Succ i) k) (Imp (lookup O C i A)
 (J.witness S N Q (worker_bound N) Zero k C n D E i A)).
Definition environment O S N Q k C n D E:=And (scoped N n k E)
 (And (ArithmeticHereditaryNormalSyntax.environment N n E) (alls 2 (syntax_bound O)
 (point (up_parameters 2 O) (up_parameters 2 S) (up_parameters 2 N) (up_parameters 2 Q) (up 2 k)
 (up 2 C) (up 2 n) (up 2 D) (up 2 E) (Var 1) (Var 0)))).
Lemma point_ren O S N Q k C n D E i A f:rename_formula f (point O S N Q k C n D E i A)=
 point (rename_parameters f O) (rename_parameters f S) (rename_parameters f N) (rename_parameters f Q)
 (rn f k) (rn f C) (rn f n) (rn f D) (rn f E) (rn f i) (rn f A).
Proof. unfold point;cbn [rename_formula rename_term];rewrite lookup_rename,J.witness_rename;reflexivity. Qed.
Lemma point_sub O S N Q k C n D E i A f:subst_formula f (point O S N Q k C n D E i A)=
 point (subst_parameters f O) (subst_parameters f S) (subst_parameters f N) (subst_parameters f Q)
 (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f i) (subst_term f A).
Proof. unfold point;cbn [subst_formula subst_term];rewrite lookup_subst,J.witness_subst;reflexivity. Qed.
Lemma environment_ren O S N Q k C n D E f:rename_formula f (environment O S N Q k C n D E)=
 environment (rename_parameters f O) (rename_parameters f S) (rename_parameters f N) (rename_parameters f Q)
 (rn f k) (rn f C) (rn f n) (rn f D) (rn f E).
Proof. unfold environment;cbn [rename_formula];rewrite scoped_rename,ArithmeticHereditaryNormalSyntax.environment_rename,
 ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,!up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma environment_sub O S N Q k C n D E f:subst_formula f (environment O S N Q k C n D E)=
 environment (subst_parameters f O) (subst_parameters f S) (subst_parameters f N) (subst_parameters f Q)
 (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E).
Proof. unfold environment;cbn [subst_formula];rewrite scoped_subst,ArithmeticHereditaryNormalSyntax.environment_subst,
 ArithmeticUniversalBlocks.block_subst,point_sub,!up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma environment_bounded O S N Q k C n D E:bounded (environment O S N Q k C n D E).
Proof. unfold environment,point;apply bounded_and;[apply scoped_bounded|apply bounded_and;[apply ArithmeticHereditaryNormalSyntax.environment_bounded|]].
 apply alls_bounded,bounded_imp;[constructor|apply bounded_imp;[apply lookup_bounded|apply J.witness_bounded]]. Qed.
Definition use G O S N Q k C n D E i A (h:derives G (environment O S N Q k C n D E))
 (ix:derives G (Le (Succ i) k)) (look:derives G (lookup O C i A)):
 derives G (J.witness S N Q (worker_bound N) Zero k C n D E i A).
Proof.
 pose (a:=fun j:nat=>match j with 0=>A|_=>i end).
 assert (bb:forall j,j<2->derives G (Le (a j) (syntax_bound O))).
 { intros [|[|j]] s;try lia.
   - apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [C;i;A] 2 look).
   - apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [C;i;A] 1 look). }
 pose proof (ArithmeticUniversalBlocks.assigned 2 G (syntax_bound O) _ a bb (and_right _ _ _ (and_right _ _ _ h))) as p.
 rewrite point_sub,!parameters_assign,!ArithmeticLocalAssignments.assign_up in p;exact (imp_elim _ _ _ (imp_elim _ _ _ p ix) look).
Defined.
Definition rewidth G S N Q L k C n D E i A
 (w:derives G (J.witness S N Q L Zero k C n D E i A)):
 derives G (J.witness S N Q (worker_bound N) Zero k C n D E i A).
Proof.
 unfold J.witness in w;eapply eliminate;[|exact w];unfold raise;rewrite J.witness_rename.
 eapply (J.witness_intro _ (up_parameters 2 S) (up_parameters 2 N) (up_parameters 2 Q) (up 2 (worker_bound N))
  Zero (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (up 2 i) (up 2 A) (Var 1) (Var 0)).
 - apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [up 2 E;up 2 i;Var 1] 2 (and_left _ _ _ (here _ _))).
 - apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [Zero;up 2 n;up 2 E;up 2 A;Var 0] 4 (and_left _ _ _ (and_right _ _ _ (here _ _)))).
 - eapply and_left;apply here.
 - eapply and_left;eapply and_right;apply here.
 - eapply and_left;do 2 eapply and_right;apply here.
 - do 3 eapply and_right;apply here.
Defined.
Definition from_frame G F0 (v:nat->term) k C (ready:M.ready G F0) (state:derives G (F.state F0 v k C)):
 derives G (environment (F.origin F0) (F.classes F0) (F.terminal F0) (F.destination F0) k C (v 12) (v 13) (v 14)).
Proof.
 pose proof (M.terminal_cover _ _ _ _ _ ready state) as cover.
 pose proof (ArithmeticFusedZeroFrameBounds.terminal_environment _ _ _ _ _ state (ready M.terminal_model) cover) as pair0.
 apply and_intro;[eapply and_left;exact pair0|apply and_intro;[eapply and_right;exact pair0|]].
 unfold point;apply introduce,imp_intro,imp_intro.
 match goal with |-derives ?H _=>assert (mv:V.move G H (fun i=>2+i)) by (intros X h;do 2 apply under;exact (push 2 (syntax_bound (F.origin F0)) G _ h)) end.
 pose proof (V.ready_at _ _ _ mv F0 ready) as rr. pose proof (mv _ state) as ss;rewrite ArithmeticFusedZeroFrameActions.state_ren in ss.
 eapply rewidth;eapply ArithmeticFusedZeroVariable.witness;
 [exact (M.interpreted_frame _ _ _ _ _ rr ss)|exact (ArithmeticFusedZeroFrameBounds.environment _ _ _ _ _ ss)|
  exact (ArithmeticFusedZeroFrameBounds.local_conditions _ _ _ _ _ ss)|exact (rr M.terminal_model)|
  exact (M.terminal_cover _ _ _ _ _ rr ss)|apply under,here|apply here].
Defined.
Definition ordinary G O S N Q k C n D E (h:derives G (environment O S N Q k C n D E))
 (rigid:derives G (ArithmeticFusedSpineImages.images N k E)):
 derives G (J.environment O N Q (worker_bound N) Zero k C n D E).
Proof.
 apply and_intro;[eapply and_left;exact h|apply and_intro;[eapply and_left;eapply and_right;exact h|]].
 unfold J.entries,J.point;apply introduce,imp_intro,imp_intro.
 match goal with |-derives ?H _=>assert (mv:V.move G H (fun i=>2+i)) by (intros X p;do 2 apply under;exact (push 2 (syntax_bound O) G _ p)) end.
 pose proof (mv _ h) as hh;rewrite environment_ren in hh. pose proof (mv _ rigid) as rr;rewrite ArithmeticFusedSpineImages.images_ren in rr.
 pose proof (use _ _ _ _ _ _ _ _ _ _ (Var 1) (Var 0) hh (under _ _ _ (here _ _)) (here _ _)) as wit.
 unfold J.witness in wit;eapply eliminate;[|exact wit];unfold raise;rewrite J.witness_rename.
 match goal with |-derives (?head::context 2 ?l ?G0) _=>pose (mm:=V.raised 2 l G0 head) end.
 pose proof (mm _ rr) as rigid2;rewrite ArithmeticFusedSpineImages.images_ren in rigid2.
 eapply (J.witness_intro _ _ _ _ _ Zero _ _ _ _ _ _ _ (Var 1) (Var 0)).
 - apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [_;_;Var 1] 2 (and_left _ _ _ (here _ _))).
 - apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [Zero;_;_;_;Var 0] 4 (and_left _ _ _ (and_right _ _ _ (here _ _)))).
 - eapply and_left;apply here.
 - eapply and_left;eapply and_right;apply here.
 - eapply and_left;do 2 eapply and_right;apply here.
 - apply imp_intro,false_elim;eapply imp_elim;[apply under;eapply ArithmeticFusedSpineImages.use;
   [exact rigid2|exact (mm _ (under _ _ _ (here _ _)))|eapply and_left;apply here]|apply here].
Defined.
End ArithmeticFusedIndexedFormationFrozen.
Print Assumptions ArithmeticFusedIndexedFormationFrozen.from_frame.
Print Assumptions ArithmeticFusedIndexedFormationFrozen.ordinary.
