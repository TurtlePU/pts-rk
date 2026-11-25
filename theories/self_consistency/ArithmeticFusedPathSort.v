(** The literal sort and its classifier retain their typing along every
    bounded insertion path. The destination head bound comes from the two
    accepted insertion and shift rows. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticTreeCodes ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticAdditionOrder
 ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallArguments ArithmeticFactTransport ArithmeticStructuralCallBounds
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments
 ArithmeticFiniteComprehension ArithmeticFiniteSets ArithmeticFiniteSetActions ArithmeticInductionSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticAuxiliaryTypingConstructors
 ArithmeticOffsetShiftCoherenceOperations ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetOrigin
 ArithmeticTypingOffsetReamount ArithmeticTypingOffsetInsertion ArithmeticTypingOffsetModels ArithmeticTypingOffsetHeads ArithmeticTypingOffsetLeaves ArithmeticTypingOffsetResults
 ArithmeticTypingOffsetOperations ArithmeticFusedFutureEntry ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedFrame
 ArithmeticFusedFutureInsertionBinder ArithmeticFusedInsertionPaths ArithmeticTypedEnvironmentSyntax.
Module ArithmeticFusedPathSort.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module H:=ArithmeticFusedInsertionPaths.ArithmeticFusedInsertionPaths.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation fact:=ArithmeticCheckerFacts.fact.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation ty P:=(ArithmeticTypedEnvironmentSyntax.typing (ArithmeticFusedFutureEntry.readout (W.core P))).
Local Abbreviation model P:=(ArithmeticTypingOffsetSetup.conditions (W.core P)).
Local Abbreviation grade P g i:=(fact (Q.src_original (W.core P)) (Succ (Q.src_bound (W.core P))) Natural [g;i]).
Local Abbreviation sort g:=(unary StructuralCodes.TSort g).
Local Abbreviation z0:=(nc 0).
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.
Local Ltac field H0:=first [exact H0|exact (and_left _ _ _ H0)|let K:=constr:(and_right _ _ _ H0) in field K].
Definition doubled G T b op xs i (pos:derives G (Le (Succ Zero) (ArithmeticTreeCodes.numeral (opcode_number op))))
  (h:derives G (fact T (Succ b) op xs)) :
  derives G (Le (Add (nth i xs Zero) (nth i xs Zero)) b).
Proof.
  eapply transitive;[apply ArithmeticAdditionOrder.monotone;apply ArithmeticCallBounds.field|].
  eapply transitive;[eapply ArithmeticCallBounds.forget_successor;apply ArithmeticCallBounds.double_right;exact pos|].
  apply ArithmeticDiscreteOrder.reflects;eapply and_left;exact h.
Defined.
Definition max_sum G n d b (hn:derives G (Le (Add n n) b)) (hd:derives G (Le (Add d d) b)) :
  derives G (Le (Add n d) b).
Proof.
  eapply or_elim;[apply (ArithmeticDiscreteOrder.compare G n d)| |].
  - eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,here|apply under;exact hd].
  - eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;
      eapply transitive;[apply successor_right,reflexive|apply here]|apply under;exact hn].
Defined.
Definition head G P n D t A d I k Y y B (hp:derives G (model P)) (ask:derives G (W.possible P n D t A d I k Y y B)) :
  derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [Add n d;Y;y;B]) (Q.out_aux_bound (W.core P))).
Proof.
  pose (q:=ArithmeticTypingOffsetReamount.at_amount (W.core P) d I).
  pose proof (and_right _ _ _ (and_left _ _ _ ask)) as world.
  pose proof (ArithmeticFusedFutureInsertionBinder.admissible _ _ _ _ _ _ _ _ hp world) as hq.
  assert (sn:derives G (Le (Add n n) (Q.context_bound q))).
  { exact (doubled G I (Q.context_bound q) Context [n;D;k;Y] 0 ltac:(apply ArithmeticSuccessorDeductions.successor_monotone,zero) ltac:(field world)). }
  assert (sd:derives G (Le (Add d d) (Q.context_bound q))).
  { eapply transitive;[|exact (ArithmeticTypingOffsetSetup.offset_context_capacity _ q hq)].
    exact (doubled G (Q.offset_table q) (Q.offset_bound q) Shift [k;d;t;y] 1 ltac:(apply ArithmeticSuccessorDeductions.successor_monotone,zero) ltac:(field ask)). }
  eapply transitive;[|exact (ArithmeticTypingOffsetSetup.typing_head_capacity _ q hq)].
  apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;[exact (max_sum _ _ _ _ sn sd)|]].
  apply ArithmeticStructuralCallBounds.pair_monotone;[apply ArithmeticDiscreteOrder.reflects;
    exact (ArithmeticCheckerFacts.field_bound _ _ _ Context [n;D;k;Y] 3 ltac:(field world))|].
  apply ArithmeticStructuralCallBounds.pair_monotone;[exact (ArithmeticTypingOffsetHeads.offset_field _ q k t y 3 hq ltac:(field ask))|
    apply ArithmeticStructuralCallBounds.pair_monotone;[exact (ArithmeticTypingOffsetHeads.offset_field _ q k A B 3 hq ltac:(field ask))|apply reflexive]].
Defined.
Definition value P g n D t A:=And (Eq t (sort g)) (And (Eq A (sort z0)) (ty P n D t A)).
Definition after G P g i n D t A d I k Y y B (hp:derives G (model P)) (gr:derives G (grade P g i))
  (subject:derives G (Eq t (sort g))) (classifier:derives G (Eq A (sort z0)))
  (ask:derives G (W.possible P n D t A d I k Y y B)) : derives G (value P g (Add n d) Y y B).
Proof.
  pose (q:=ArithmeticTypingOffsetReamount.at_amount (W.core P) d I).
  pose proof (and_right _ _ _ (and_left _ _ _ ask)) as world.
  pose proof (ArithmeticFusedFutureInsertionBinder.admissible _ _ _ _ _ _ _ _ hp world) as hq.
  pose proof (ArithmeticTypingOffsetOperations.offset_model _ q hq) as shift.
  assert (su:derives G (off (W.core P) k d (sort g) y)).
  { eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ ask))].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact subject|split;[apply eq_reflexivity|exact tt]]]]. }
  assert (sv:derives G (off (W.core P) k d (sort z0) B)).
  { eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ (and_right _ _ _ ask))].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact classifier|split;[apply eq_reflexivity|exact tt]]]]. }
  pose proof (ArithmeticOffsetShiftCoherenceOperations.sort_value G _ _ _ _ k d g y shift su) as sy.
  pose proof (ArithmeticOffsetShiftCoherenceOperations.sort_value G _ _ _ _ k d z0 B shift sv) as sB.
  apply and_intro;[exact sy|apply and_intro;[exact sB|]].
  eapply ArithmeticTypingOffsetLeaves.values_transport;[exact sy|exact sB|eapply ArithmeticAuxiliaryTypingConstructors.sort];
    [exact (ArithmeticTypingOffsetSetup.target_auxiliary _ q hq)|exact (ArithmeticTypingOffsetSetup.original_auxiliary_capacity _ q hq)
    |field world|exact (ArithmeticTypingOffsetModels.old_fact _ q Natural [g;i] hq gr)
    |exact (ArithmeticTypingOffsetResults.bound _ q _ _ y B _ _ sy sB (head _ _ _ _ _ _ _ _ _ _ _ _ hp ask))].
Defined.
Definition test P g x s n D t A:=Imp (Eq x (H.node s n D t A)) (value P g n D t A).
Definition at_node P g x:=alls 5 (H.limit P) (test (W.up0 5 P) (up 5 g) (up 5 x) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P g:=at_node (W.ren S P) (shift_term g) (Var 0).
Lemma value_ren P g n D t A f:rename_formula f (value P g n D t A)=value (W.ren f P) (rn f g) (rn f n) (rn f D) (rn f t) (rn f A).
Proof. unfold value;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.typing_rename;reflexivity. Qed.
Lemma value_sub P g n D t A f:subst_formula f (value P g n D t A)=value (W.sub f P) (sb f g) (sb f n) (sb f D) (sb f t) (sb f A).
Proof. unfold value;cbn [subst_formula];rewrite ArithmeticTypedEnvironmentSyntax.typing_subst;reflexivity. Qed.
Lemma test_ren P g x s n D t A f:rename_formula f (test P g x s n D t A)=test (W.ren f P) (rn f g) (rn f x) (rn f s) (rn f n) (rn f D) (rn f t) (rn f A).
Proof. unfold test;cbn [rename_formula];rewrite H.node_ren,value_ren;reflexivity. Qed.
Lemma test_sub P g x s n D t A f:subst_formula f (test P g x s n D t A)=test (W.sub f P) (sb f g) (sb f x) (sb f s) (sb f n) (sb f D) (sb f t) (sb f A).
Proof. unfold test;cbn [subst_formula];rewrite H.node_sub,value_sub;reflexivity. Qed.
Lemma node_ren P g x f:rename_formula f (at_node P g x)=at_node (W.ren f P) (rn f g) (rn f x).
Proof. unfold at_node;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,test_ren,H.limit_ren,W.ren_up,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma node_sub P g x f:subst_formula f (at_node P g x)=at_node (W.sub f P) (sb f g) (sb f x).
Proof. unfold at_node;rewrite ArithmeticUniversalBlocks.block_subst,test_sub,H.limit_sub,W.sub_up,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma property_ren P g f:rename_formula (lift_rename f) (property P g)=property (W.ren f P) (rn f g).
Proof. unfold property;rewrite node_ren,ArithmeticFormulaActions.rename_shift;f_equal;exact (W.ren_up 1 P f). Qed.
Lemma property_inst P g x:inst x (property P g)=at_node P g x.
Proof. unfold property,inst;rewrite node_sub,ArithmeticFusedFutureGuardedFrame.parameters_inst,instantiate_shift_term;reflexivity. Qed.
Lemma property_bounded P g:bounded (property P g).
Proof. apply alls_bounded,bounded_imp;[constructor|apply bounded_and;[constructor|apply bounded_and;[constructor|apply ArithmeticTypedEnvironmentSyntax.typing_bounded]]]. Qed.
Definition introduce_value G P g s n D t A (v:derives G (value P g n D t A)) :
  derives G (at_node P g (H.node s n D t A)).
Proof.
  pose proof (push 5 (H.limit P) G _ v) as shifted;unfold raise in shifted;rewrite value_ren in shifted.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
  match goal with |- derives (?e::?J) _ => pose proof (here J e) as same end.
  unfold up in same;rewrite H.node_ren in same.
  pose (src:=[up 5 s;up 5 n;up 5 D;up 5 t;up 5 A]). pose (dst:=[Var 4;Var 3;Var 2;Var 1;Var 0]).
  pose proof (ArithmeticCallArguments.tuple_argument src dst _ 1 same) as en.
  pose proof (ArithmeticCallArguments.tuple_argument src dst _ 2 same) as ed.
  pose proof (ArithmeticCallArguments.tuple_argument src dst _ 3 same) as et.
  pose proof (ArithmeticCallArguments.tuple_argument src dst _ 4 same) as ea.
  apply and_intro;[eapply ArithmeticEquality.transitivity;[apply symmetry;exact et|apply under;field shifted]|].
  apply and_intro;[eapply ArithmeticEquality.transitivity;[apply symmetry;exact ea|apply under;field shifted]|].
  eapply ArithmeticFactTransport.transport;[|apply under;exact (and_right _ _ _ (and_right _ _ _ shifted))].
  split;[exact en|split;[exact ed|split;[exact et|split;[exact ea|exact tt]]]].
Defined.
Definition extract G P g s n D t A (fit:derives G (Le (H.node s n D t A) (H.limit P)))
  (h:derives G (at_node P g (H.node s n D t A))) : derives G (value P g n D t A).
Proof.
  pose (f:=fun i=>match i with 0=>A|1=>t|2=>D|3=>n|_=>s end).
  assert (hb:forall i,i<5->derives G (Le (f i) (H.limit P))).
  { intros [|[|[|[|[|i]]]]] hi;try lia;unfold f.
    all: eapply transitive;[|exact fit];
    first [exact (ArithmeticCallBounds.field 0 [s;n;D;t;A] G)|exact (ArithmeticCallBounds.field 1 [s;n;D;t;A] G)
      |exact (ArithmeticCallBounds.field 2 [s;n;D;t;A] G)|exact (ArithmeticCallBounds.field 3 [s;n;D;t;A] G)
      |exact (ArithmeticCallBounds.field 4 [s;n;D;t;A] G)]. }
  pose proof (ArithmeticUniversalBlocks.assigned 5 G _ _ f hb h) as p.
  rewrite test_sub,W.sub_assign,!ArithmeticLocalAssignments.assign_up in p.
  exact (imp_elim _ _ _ p (eq_reflexivity _ _)).
Defined.
Definition preserved G P g i U (m:derives G (model P)) (gr:derives G (grade P g i))
  (table:derives G (ArithmeticFiniteSets.realizes (property P g) U (Succ (H.limit P)))) :
  derives G (H.closed P U).
Proof.
  pose (b:=H.box P). pose (f:=fun j=>11+j).
  pose proof (push 11 b G _ m) as pm;unfold raise in pm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in pm.
  pose proof (push 11 b G _ gr) as pg;unfold raise in pg;rewrite ArithmeticCheckerFacts.fact_rename in pg.
  pose proof (push 11 b G _ table) as pu;unfold raise in pu;rewrite ArithmeticFiniteSetActions.realizes_rename,property_ren in pu.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro.
  pose (P':=W.up0 11 P). pose (g':=up 11 g).
  match goal with |- derives ?J _ =>
    pose proof (H.edge J P' (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)
      (under _ _ _ (under _ _ _ (here _ _))) (under _ _ _ (here _ _))) as path0;
    assert (fields:derives J (ArithmeticFiniteSets.realizes (property P' g') (up 11 U) (Succ (H.limit P')))) by (apply under,under,under;exact pu) end.
  pose proof (ArithmeticFiniteSetActions.use_member _ _ _ _ _ fields (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (and_left _ _ _ path0))) as earlier.
  pose proof (ArithmeticFiniteSetActions.use_member _ _ _ _ _ fields (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (and_left _ _ _ (and_right _ _ _ path0)))) as later.
  rewrite !property_inst in earlier,later.
  pose proof (extract _ P' g' (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (and_left _ _ _ path0)
     (forward _ _ _ earlier (here _ _))) as previous.
  eapply backward;[exact later|apply introduce_value].
  eapply (after _ P' g' (up 11 i) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
    [apply under,under,under;exact pm|apply under,under,under;exact pg|field previous|field previous|apply under,here].
Defined.
Definition on_path G P g i s n D x (m:derives G (model P)) (gr:derives G (grade P g i))
  (initial:derives G (ty P n D (sort g) (sort z0)))
  (p:derives G (H.path P (H.node s n D (sort g) (sort z0)) x)) : derives G (at_node P g x).
Proof.
  rewrite <-property_inst; eapply (H.induction _ _ _ _ (property P g));[apply property_bounded|exact p| |].
  - rewrite property_inst;apply introduce_value,and_intro;[apply eq_reflexivity|apply and_intro;[apply eq_reflexivity|exact initial]].
  - intros J f carry U table;rewrite property_ren in table.
    pose proof (carry _ m) as models;rewrite ArithmeticTypingOffsetSetup.conditions_rename in models.
    pose proof (carry _ gr) as graded;rewrite ArithmeticCheckerFacts.fact_rename in graded.
    exact (preserved J (W.ren f P) (rn f g) (rn f i) U models graded table).
Defined.
Definition valid G P g i s n D (m:derives G (model P)) (gr:derives G (grade P g i))
  (initial:derives G (ty P n D (sort g) (sort z0))) :
  derives G (H.validity P (H.node s n D (sort g) (sort z0))).
Proof.
  pose (b:=H.limit P). pose proof (push 5 b G _ m) as pm;unfold raise in pm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in pm.
  pose proof (push 5 b G _ gr) as pg;unfold raise in pg;rewrite ArithmeticCheckerFacts.fact_rename in pg.
  pose proof (push 5 b G _ initial) as base;unfold raise in base;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in base.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
  match goal with |- derives (?p::?J) _ => pose proof (here J p) as h end.
  unfold up in h;rewrite H.node_ren in h.
  pose proof (on_path _ (W.up0 5 P) (up 5 g) (up 5 i) (up 5 s) (up 5 n) (up 5 D) _
    (under _ _ _ pm) (under _ _ _ pg) (under _ _ _ base) h) as invariant.
  exact (and_right _ _ _ (and_right _ _ _ (extract _ (W.up0 5 P) (up 5 g) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)
    (and_left _ _ _ (and_right _ _ _ h)) invariant))).
Defined.
Definition from_original G P g i s n D (m:derives G (model P)) (gr:derives G (grade P g i))
  (source:derives G (ArithmeticTypingOffsetOrigin.origin (W.core P) n D (sort g) (sort z0))) :
  derives G (H.validity P (H.node s n D (sort g) (sort z0))).
Proof. eapply valid;[exact m|exact gr|].
  exact (ArithmeticTypingOffsetInsertion.auxiliary_fact _ (W.core P) ArithmeticNormalizedProgram.Typing
    [n;D;sort g;sort z0] m source).
Defined.
End ArithmeticFusedPathSort.
Print Assumptions ArithmeticFusedPathSort.head.
Print Assumptions ArithmeticFusedPathSort.after.
Print Assumptions ArithmeticFusedPathSort.valid.
Print Assumptions ArithmeticFusedPathSort.from_original.
