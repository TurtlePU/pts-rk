(** Bounded path induction constructs the annotation's matching trace.
    The existential annotation at the destination follows the very same
    insertions while retaining low normality and its source code price. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCallArguments
 ArithmeticCallBounds ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments
 ArithmeticFiniteComprehension ArithmeticFiniteSets ArithmeticFiniteSetActions ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedInsertionPaths ArithmeticFusedScopedPaths ArithmeticFusedAnnotationTrail.
Module ArithmeticFusedAnnotationPaths.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Module T:=ArithmeticFusedAnnotationTrail.ArithmeticFusedAnnotationTrail.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module H:=ArithmeticFusedScopedPaths.ArithmeticFusedScopedPaths.
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation limit P:=(ArithmeticFusedInsertionPaths.limit (T.world P)).
Local Abbreviation box P:=(ArithmeticFusedInsertionPaths.box (T.world P)).
Definition lift n:=T.ren (fun j=>n+j).
Local Ltac field H0:=first [exact H0|exact (and_left _ _ _ H0)|let J:=constr:(and_right _ _ _ H0) in field J].
Lemma lift_ren n P f:T.ren (lift_many n f) (lift n P)=lift n (T.ren f P).
Proof. destruct P;unfold lift,T.ren,T.action;cbn;f_equal;first [apply W.ren_up|apply ArithmeticBoundedClauseSyntax.up_rename]. Qed.
Lemma lift_sub n P f:T.sub (ArithmeticGroundHornSyntax.lifts n f) (lift n P)=lift n (T.sub f P).
Proof. destruct P;unfold lift,T.ren,T.sub,T.action;cbn;f_equal;first [apply W.sub_up|apply ArithmeticGroundHornSyntax.lifted_up]. Qed.
Lemma assigned n P a:T.sub (ArithmeticLocalAssignments.assign n a) (lift n P)=P.
Proof. destruct P;unfold lift,T.ren,T.sub,T.action;cbn;f_equal;first [apply W.sub_assign|apply ArithmeticLocalAssignments.assign_up]. Qed.
Definition test P x s n D t A:=Imp (Eq x (node s n D t A)) (T.value P s n D).
Definition at_node P x:=alls 5 (limit P) (test (lift 5 P) (up 5 x) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_node (T.ren S P) (Var 0).
Lemma test_ren P x s n D t A f:rename_formula f (test P x s n D t A)=
 test (T.ren f P) (rn f x) (rn f s) (rn f n) (rn f D) (rn f t) (rn f A).
Proof. unfold test;cbn [rename_formula];rewrite H.node_ren,T.value_ren;reflexivity. Qed.
Lemma test_sub P x s n D t A f:subst_formula f (test P x s n D t A)=
 test (T.sub f P) (sb f x) (sb f s) (sb f n) (sb f D) (sb f t) (sb f A).
Proof. unfold test;cbn [subst_formula];rewrite H.node_sub,T.value_sub;reflexivity. Qed.
Lemma node_ren P x f:rename_formula f (at_node P x)=at_node (T.ren f P) (rn f x).
Proof. unfold at_node;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,test_ren,H.limit_ren,lift_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma node_sub P x f:subst_formula f (at_node P x)=at_node (T.sub f P) (sb f x).
Proof. unfold at_node;rewrite ArithmeticUniversalBlocks.block_subst,test_sub,H.limit_sub,lift_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma property_ren P f:rename_formula (lift_rename f) (property P)=property (T.ren f P).
Proof. unfold property;rewrite node_ren,T.ren_shift;reflexivity. Qed.
Lemma property_inst P x:inst x (property P)=at_node P x.
Proof. unfold property,inst;rewrite node_sub,T.inst0;reflexivity. Qed.
Lemma property_bounded P:bounded (property P).
Proof. apply alls_bounded,bounded_imp;[constructor|apply T.value_bounded]. Qed.

Definition transport G P s n D s' n' D'
 (es:derives G (Eq s s')) (en:derives G (Eq n n')) (ed:derives G (Eq D D'))
 (v:derives G (T.value P s n D)) : derives G (T.value P s' n' D').
Proof.
 pose proof (eq_subst G s s' (T.value (T.ren S P) (Var 0) (shift_term n) (shift_term D)) es) as t1.
 pose proof (eq_subst G n n' (T.value (T.ren S P) (shift_term s') (Var 0) (shift_term D)) en) as t2.
 pose proof (eq_subst G D D' (T.value (T.ren S P) (shift_term s') (shift_term n') (Var 0)) ed) as t3.
 unfold inst in t1,t2,t3;rewrite !T.value_sub,!T.inst0,!instantiate_shift_term in t1,t2,t3.
 exact (t3 (t2 (t1 v))).
Defined.

Definition introduce G P s n D t A (v:derives G (T.value P s n D)) : derives G (at_node P (node s n D t A)).
Proof.
 pose proof (push 5 (limit P) G _ v) as vv;unfold raise in vv;rewrite T.value_ren in vv.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?e::?J) _ => pose proof (here J e) as same end.
 unfold up in same;rewrite H.node_ren in same.
 pose (src:=[up 5 s;up 5 n;up 5 D;up 5 t;up 5 A]). pose (dst:=[Var 4;Var 3;Var 2;Var 1;Var 0]).
 eapply transport;[exact (ArithmeticCallArguments.tuple_argument src dst _ 0 same)
  |exact (ArithmeticCallArguments.tuple_argument src dst _ 1 same)
  |exact (ArithmeticCallArguments.tuple_argument src dst _ 2 same)|apply under;exact vv].
Defined.
Definition extract G P s n D t A (fit:derives G (Le (node s n D t A) (limit P)))
 (h:derives G (at_node P (node s n D t A))) : derives G (T.value P s n D).
Proof.
 pose (f:=fun i=>match i with 0=>A|1=>t|2=>D|3=>n|_=>s end).
 assert (hb:forall i,i<5->derives G (Le (f i) (limit P))).
 { intros [|[|[|[|[|i]]]]] hi;try lia;unfold f.
   all: eapply transitive;[|exact fit];
   first [exact (ArithmeticCallBounds.field 0 [s;n;D;t;A] G)|exact (ArithmeticCallBounds.field 1 [s;n;D;t;A] G)
     |exact (ArithmeticCallBounds.field 2 [s;n;D;t;A] G)|exact (ArithmeticCallBounds.field 3 [s;n;D;t;A] G)
     |exact (ArithmeticCallBounds.field 4 [s;n;D;t;A] G)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 5 G _ _ f hb h) as p.
 rewrite test_sub,assigned,!ArithmeticLocalAssignments.assign_up in p.
 exact (imp_elim _ _ _ p (eq_reflexivity _ _)).
Defined.

Definition preserved G P i size U (m:derives G (T.resources P i size))
 (table:derives G (ArithmeticFiniteSets.realizes (property P) U (Succ (limit P)))) :
 derives G (H.closed (T.world P) U).
Proof.
 pose proof (push 11 (box P) G _ m) as pm;unfold raise in pm;rewrite T.resources_ren in pm.
 pose proof (push 11 (box P) G _ table) as pu;unfold raise in pu;
 rewrite ArithmeticFiniteSetActions.realizes_rename,property_ren in pu;
 cbn [rename_term] in pu;rewrite H.limit_ren in pu.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro.
 pose (P':=lift 11 P).
 match goal with |- derives ?J _ =>
   pose proof (H.edge J (T.world P') (Var 10) (Var 9) (Var 8) (Var 7) (Var 6)
     (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)
     (under _ _ _ (under _ _ _ (here _ _))) (under _ _ _ (here _ _))) as edge;
   assert (fields:derives J (ArithmeticFiniteSets.realizes (property P') (up 11 U) (Succ (limit P')))) by
     (apply under,under,under;exact pu) end.
 pose proof (ArithmeticFiniteSetActions.use_member _ _ _ _ _ fields (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (and_left _ _ _ edge))) as earlier.
 pose proof (ArithmeticFiniteSetActions.use_member _ _ _ _ _ fields (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (and_left _ _ _ (and_right _ _ _ edge)))) as later.
 rewrite !property_inst in earlier,later.
 pose proof (extract _ P' (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (and_left _ _ _ edge)
      (forward _ _ _ earlier (here _ _))) as previous.
 eapply backward;[exact later|apply introduce].
 eapply (T.step _ P' (Var 10) (Var 9) (Var 8) (Var 5) (Var 4) (Var 3) (Var 2) (up 11 i) (up 11 size));
   [apply under,under,under;exact pm|exact previous| |apply under,under,here].
 match goal with |-derives (?at_source :: ?request :: ?paid :: ?J) _ =>
   pose proof (under _ at_source _ (here (paid::J) request)) as ask end.
 apply and_intro;[field (and_left _ _ _ ask)|field ask].
Defined.
Definition on_path G P i size s n D t A x (m:derives G (T.resources P i size))
 (initial:derives G (T.value P s n D))
 (p:derives G (H.path (T.world P) (node s n D t A) x)) : derives G (at_node P x).
Proof.
 rewrite <-property_inst;eapply (H.induction _ _ _ _ (property P));[apply property_bounded|exact p| |].
 - rewrite property_inst;apply introduce;exact initial.
 - intros J f carry U table;rewrite property_ren in table.
   pose proof (carry _ m) as res;rewrite T.resources_ren in res.
   exact (preserved J (T.ren f P) (rn f i) (rn f size) U res table).
Defined.
End ArithmeticFusedAnnotationPaths.
Print Assumptions ArithmeticFusedAnnotationPaths.on_path.
