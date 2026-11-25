(** Bounded induction on the five decoded fields of a graded path vertex.
    A motive is any bounded EA formula with five local variables. Proofs
    of its preservation receive the actual insertion and the accumulated
    charge, in a context that may have additional assumptions. *)
From Stdlib Require Import Lists.List Lia Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCallArguments ArithmeticCallBounds
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticFormulaActions ArithmeticFormulaSubstitution ArithmeticSubstitutionComposition
 ArithmeticGroundHornSyntax ArithmeticDigitSubstitution ArithmeticQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks ArithmeticFiniteSets ArithmeticFiniteSetActions
 ArithmeticTypingOffsetParameters ArithmeticDomainSyntax ArithmeticFusedFutureGuardedWorld ArithmeticFusedInsertionPaths ArithmeticFusedScopedPaths ArithmeticFusedGradedPaths ArithmeticFusedPathClosure.
Module ArithmeticFusedVertexInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Module H:=ArithmeticFusedScopedPaths.ArithmeticFusedScopedPaths.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module P:=ArithmeticFusedGradedPaths.ArithmeticFusedGradedPaths.
Module C:=ArithmeticFusedPathClosure.ArithmeticFusedPathClosure.
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation limit:=ArithmeticFusedInsertionPaths.limit.
Local Abbreviation box:=ArithmeticFusedInsertionPaths.box.
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.
Definition bindings (rho:nat->term) a n D t A i :=
 match i with 0=>A|1=>t|2=>D|3=>n|4=>a|S (S (S (S (S j))))=>rho j end.
Definition args (a n D t A:term) (i:nat) := match i with 0=>A|1=>t|2=>D|3=>n|_=>a end.
Definition value V rho a n D t A := subst_formula (bindings rho a n D t A) V.
Lemma bindings_up rho a n D t A x : sb (bindings rho a n D t A) (up 5 x)=sb rho x.
Proof. unfold up;rewrite subst_rename_term;reflexivity. Qed.
Lemma bindings_ren_up f a n D t A x : sb (bindings (fun i=>Var(f i)) a n D t A) (up 5 x)=rn f x.
Proof. rewrite bindings_up;apply ArithmeticSubstitutionComposition.term_variables. Qed.
Lemma bindings_ren f a n D t A i : bindings (fun h=>Var(f h)) a n D t A i =
 ArithmeticLocalAssignments.assign 5 (args a n D t A) (lift_many 5 f i).
Proof. destruct i as [|[|[|[|[|i]]]]];try reflexivity.
 change (Var (f i)=ArithmeticLocalAssignments.assign 5 (args a n D t A) (lift_many 5 f (5+i))).
 rewrite lift_many_after,ArithmeticLocalAssignments.assign_after;reflexivity. Qed.
Lemma eval_renaming V f a n D t A : value V (fun i=>Var(f i)) a n D t A =
 subst_formula (ArithmeticLocalAssignments.assign 5 (args a n D t A)) (rename_formula (lift_many 5 f) V).
Proof. unfold value;rewrite ArithmeticFormulaSubstitution.subst_rename_formula;apply ArithmeticFormulaSubstitution.subst_formula_ext,bindings_ren. Qed.
Lemma eval_initial V a n D t A : value V Var a n D t A =
 subst_formula (ArithmeticLocalAssignments.assign 5 (args a n D t A)) V.
Proof. unfold value;apply ArithmeticFormulaSubstitution.subst_formula_ext;intros [|[|[|[|[|i]]]]];try reflexivity.
 change (Var i=ArithmeticLocalAssignments.assign 5 (args a n D t A) (5+i)).
 rewrite ArithmeticLocalAssignments.assign_after;reflexivity. Qed.
Lemma value_ext V rho sigma a n D t A (agree:forall i,rho i=sigma i) :
 value V rho a n D t A=value V sigma a n D t A.
Proof. apply ArithmeticFormulaSubstitution.subst_formula_ext;intros [|[|[|[|[|i]]]]];try reflexivity;apply agree. Qed.
Lemma value_ren V rho a n D t A f : rename_formula f (value V rho a n D t A) =
 value V (fun i=>rn f (rho i)) (rn f a) (rn f n) (rn f D) (rn f t) (rn f A).
Proof. unfold value;rewrite ArithmeticFormulaActions.rename_subst_formula;apply ArithmeticFormulaSubstitution.subst_formula_ext.
 intros [|[|[|[|[|i]]]]];reflexivity. Qed.
Lemma value_sub V rho a n D t A f : subst_formula f (value V rho a n D t A) =
 value V (fun i=>sb f (rho i)) (sb f a) (sb f n) (sb f D) (sb f t) (sb f A).
Proof. unfold value;rewrite ArithmeticSubstitutionComposition.formula_comp;apply ArithmeticFormulaSubstitution.subst_formula_ext.
 intros [|[|[|[|[|i]]]]];reflexivity. Qed.

Definition test V rho x a n D t A := Imp (Eq x (node a n D t A)) (value V rho a n D t A).
Definition at_node l V rho x := alls 5 l (test V (fun i=>up 5 (rho i)) (up 5 x)
 (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property l V rho := at_node (shift_term l) V (fun i=>shift_term (rho i)) (Var 0).
Lemma at_ext l V rho sigma x (agree:forall i,rho i=sigma i):at_node l V rho x=at_node l V sigma x.
Proof. unfold at_node,test;f_equal;f_equal;apply value_ext;intro i;rewrite agree;reflexivity. Qed.
Lemma at_ren l V rho x f : rename_formula f (at_node l V rho x)=
 at_node (rn f l) V (fun i=>rn f (rho i)) (rn f x).
Proof.
 unfold at_node,test;rewrite ArithmeticBoundedClauseSyntax.all_block_rename;cbn [rename_formula].
 rewrite value_ren,H.node_ren,ArithmeticBoundedClauseSyntax.up_rename. f_equal;f_equal.
 apply value_ext;intro i;apply ArithmeticBoundedClauseSyntax.up_rename.
Qed.
Lemma at_sub l V rho x f : subst_formula f (at_node l V rho x)=
 at_node (sb f l) V (fun i=>sb f (rho i)) (sb f x).
Proof.
 unfold at_node,test;rewrite ArithmeticUniversalBlocks.block_subst;cbn [subst_formula].
 rewrite value_sub,H.node_sub,ArithmeticGroundHornSyntax.lifted_up. f_equal;f_equal.
 apply value_ext;intro i;apply ArithmeticGroundHornSyntax.lifted_up.
Qed.
Lemma property_ren l V rho f : rename_formula (lift_rename f) (property l V rho) =
 property (rn f l) V (fun i=>rn f (rho i)).
Proof. unfold property;rewrite at_ren,ArithmeticFormulaActions.rename_shift;apply at_ext;intro i;apply ArithmeticFormulaActions.rename_shift. Qed.
Lemma property_inst l V rho x : inst x (property l V rho)=at_node l V rho x.
Proof. unfold inst,property;rewrite at_sub,instantiate_shift_term;apply at_ext;intro i;apply instantiate_shift_term. Qed.
Lemma property_bounded l V rho (b:bounded V):bounded (property l V rho).
Proof. apply alls_bounded,bounded_imp;[constructor|apply ArithmeticFiniteSetActions.substitution_bounded,b]. Qed.

Local Ltac move_field h e pattern :=
 let f:=fresh in pose proof (eq_subst _ _ _ pattern e) as f;
 unfold inst in f;rewrite !value_sub,?instantiate_shift_term in f;
 cbn [subst_term replace_zero] in f;
 repeat match type of f with context [value _ (fun i=>sb (replace_zero ?x) (shift_term (?r i))) _ _ _ _ _] =>
   rewrite (value_ext _ _ r _ _ _ _ _ (fun i=>instantiate_shift_term x (r i))) in f end;
 apply f in h.
Definition transport G V rho a n D t A a' n' D' t' A'
 (same:derives G (Eq (node a n D t A) (node a' n' D' t' A')))
 (h:derives G (value V rho a n D t A)) : derives G (value V rho a' n' D' t' A').
Proof.
 pose (src:=[a;n;D;t;A]);pose (dst:=[a';n';D';t';A']).
 pose proof (ArithmeticCallArguments.tuple_argument src dst G 0 same) as ea.
 pose proof (ArithmeticCallArguments.tuple_argument src dst G 1 same) as en.
 pose proof (ArithmeticCallArguments.tuple_argument src dst G 2 same) as ed.
 pose proof (ArithmeticCallArguments.tuple_argument src dst G 3 same) as et.
 pose proof (ArithmeticCallArguments.tuple_argument src dst G 4 same) as eA.
 cbn [src dst nth] in ea,en,ed,et,eA.
 move_field h ea (value V (fun i=>shift_term (rho i)) (Var 0) (shift_term n) (shift_term D) (shift_term t) (shift_term A)).
 move_field h en (value V (fun i=>shift_term (rho i)) (shift_term a') (Var 0) (shift_term D) (shift_term t) (shift_term A)).
 move_field h ed (value V (fun i=>shift_term (rho i)) (shift_term a') (shift_term n') (Var 0) (shift_term t) (shift_term A)).
 move_field h et (value V (fun i=>shift_term (rho i)) (shift_term a') (shift_term n') (shift_term D') (Var 0) (shift_term A)).
 move_field h eA (value V (fun i=>shift_term (rho i)) (shift_term a') (shift_term n') (shift_term D') (shift_term t') (Var 0)).
 exact h.
Defined.
Definition introduce_value G l V rho a n D t A (h:derives G (value V rho a n D t A)):
 derives G (at_node l V rho (node a n D t A)).
Proof.
 pose proof (push 5 l G _ h) as raised;unfold raise in raised;rewrite value_ren in raised.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?q::?J) _=>pose proof (here J q) as same end.
 unfold up in same;rewrite H.node_ren in same.
 eapply transport;[exact same|apply under;exact raised].
Defined.
Definition extract G l V rho a n D t A (fit:derives G (Le (node a n D t A) l))
 (h:derives G (at_node l V rho (node a n D t A))) : derives G (value V rho a n D t A).
Proof.
 pose (f:=args a n D t A).
 assert (fits:forall i,i<5->derives G (Le (f i) l)).
 { intros [|[|[|[|[|i]]]]] hi;try lia;cbn [f args].
   all:eapply transitive;[|exact fit];
   first [exact (ArithmeticCallBounds.field 0 [a;n;D;t;A] G)|exact (ArithmeticCallBounds.field 1 [a;n;D;t;A] G)
     |exact (ArithmeticCallBounds.field 2 [a;n;D;t;A] G)|exact (ArithmeticCallBounds.field 3 [a;n;D;t;A] G)
     |exact (ArithmeticCallBounds.field 4 [a;n;D;t;A] G)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 5 G _ _ f fits h) as q.
 unfold test in q;cbn [subst_formula] in q;rewrite value_sub,H.node_sub,ArithmeticLocalAssignments.assign_up in q.
 rewrite (value_ext _ _ rho _ _ _ _ _ (fun i=>ArithmeticLocalAssignments.assign_up 5 f (rho i))) in q.
 exact (imp_elim _ _ _ q (eq_reflexivity _ _)).
Defined.

Lemma world_comp Q f h : W.ren h (W.ren f Q)=W.ren (fun i=>h (f i)) Q.
Proof.
 destruct Q as [core root reach price];unfold W.ren;cbn [W.core W.root W.reach W.price].
 rewrite !rename_term_comp;f_equal.
 unfold ArithmeticTypingOffsetParameters.rename_parameters;rewrite ArithmeticTypingOffsetParameters.map_parameters_compose.
 apply ArithmeticTypingOffsetParameters.map_parameters_ext;intro t;apply rename_term_comp.
Qed.
Definition step_law G Q seed g V := forall J f, C.move G J f ->
 forall a n D t A d I k Y y B,
 derives J (Le (Add a d) (W.reach (W.ren f Q))) ->
 derives J (P.possible (W.ren f Q) (rn f seed) (rn f g) n D t A d I k Y y B) ->
 derives J (value V (fun i=>Var(f i)) a n D t A) ->
 derives J (value V (fun i=>Var(f i)) (Add a d) (Add n d) Y y B).

Definition on_path G Q seed g V a n D t A a' n' D' t' A'
 (b:bounded V) (initial:derives G (value V Var a n D t A))
 (p:derives G (P.path Q seed g (node a n D t A) (node a' n' D' t' A')))
 (step:step_law G Q seed g V):derives G (value V Var a' n' D' t' A').
Proof.
 eapply extract;[exact (and_left _ _ _ (and_right _ _ _ p))|].
 rewrite <-property_inst. eapply C.induction;[apply property_bounded,b|exact p| |].
 - rewrite property_inst;apply introduce_value,initial.
 - intros J f carry U table. rewrite P.closure_ren,P.closure_inst.
   rewrite property_ren, H.limit_ren in table.
   pose (q:=W.ren f Q).
   pose (liftf:=fun i=>11+f i).
   pose proof (push 11 (box q) J _ table) as realization;unfold raise in realization.
   rewrite ArithmeticFiniteSetActions.realizes_rename,property_ren in realization;cbn [rename_term] in realization.
   unfold q in realization;rewrite H.limit_ren,world_comp in realization.
   apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro.
   match goal with |-derives (?inside::?request::?charge::?ambient) _ =>
     pose proof (under _ inside _ (under _ request _ (here ambient charge))) as paid;
     pose proof (under _ inside _ (here (charge::ambient) request)) as edge_request;
     pose proof (P.edge _ (W.up0 11 q) (up 11 (rn f seed)) (up 11 (rn f g))
       (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) paid edge_request) as edge;
     assert (candidate:derives (inside::request::charge::ambient)
       (ArithmeticFiniteSets.realizes (property (limit (W.ren liftf Q)) V (fun i=>Var(liftf i)))
         (up 11 U) (Succ (limit (W.ren liftf Q))))) by (apply under,under,under;exact realization)
   end.
   match goal with |-derives ?K _=>set (ambient_context:=K) in * end.
   pose proof (and_left _ _ _ edge) as sor;pose proof (and_left _ _ _ (and_right _ _ _ edge)) as dst.
   unfold W.up0,q in sor,dst,edge_request,paid;rewrite world_comp in sor,dst,edge_request,paid.
   unfold up in edge_request;rewrite !rename_term_comp in edge_request.
   pose proof (ArithmeticFiniteSetActions.use_member _ _ _ _ _ candidate
     (ArithmeticSuccessorDeductions.successor_monotone _ _ _ sor)) as earlier.
   pose proof (ArithmeticFiniteSetActions.use_member _ _ _ _ _ candidate
     (ArithmeticSuccessorDeductions.successor_monotone _ _ _ dst)) as later.
   rewrite !property_inst in earlier,later.
   eapply backward;[exact later|apply introduce_value].
   eapply (step _ liftf);[|exact paid|exact edge_request|].
   + intros X hx. apply under,under,under.
     pose proof (push 11 (box q) J _ (carry _ hx)) as lifted;unfold raise in lifted.
     rewrite ArithmeticDomainSyntax.rename_formula_comp in lifted;exact lifted.
   + eapply extract;[exact sor|exact (forward _ _ _ earlier (here _ _))].
Defined.
End ArithmeticFusedVertexInduction.
Print Assumptions ArithmeticFusedVertexInduction.on_path.
