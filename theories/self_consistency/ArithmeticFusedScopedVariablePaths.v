(** Bounded path induction for the dependent variable case. Initial
    lookup data and recovered insertion edges construct path validity. *)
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
 ArithmeticFusedFutureInsertionBinder ArithmeticFusedInsertionPaths ArithmeticFusedScopedPaths ArithmeticFusedScopedVariable ArithmeticTypedEnvironmentSyntax.
Module ArithmeticFusedScopedVariablePaths.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module H:=ArithmeticFusedScopedPaths.ArithmeticFusedScopedPaths.
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.
Local Abbreviation value:=ArithmeticFusedScopedVariable.value.
Local Abbreviation model P:=(ArithmeticTypingOffsetSetup.conditions (W.core P)).
Local Ltac field H0:=first [exact H0|exact (and_left _ _ _ H0)|let K:=constr:(and_right _ _ _ H0) in field K].
Definition test P x s n D t A:=Imp (Eq x (ArithmeticFusedInsertionPaths.node s n D t A)) (value P n D t A).
Definition at_node P x:=alls 5 (ArithmeticFusedInsertionPaths.limit P) (test (W.up0 5 P) (up 5 x) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_node (W.ren S P) (Var 0).
Lemma test_ren P x s n D t A f:rename_formula f (test P x s n D t A)=test (W.ren f P) (rn f x) (rn f s) (rn f n) (rn f D) (rn f t) (rn f A).
Proof. unfold test;cbn [rename_formula];rewrite ArithmeticFusedInsertionPaths.node_ren,ArithmeticFusedScopedVariable.value_ren;reflexivity. Qed.
Lemma test_sub P x s n D t A f:subst_formula f (test P x s n D t A)=test (W.sub f P) (sb f x) (sb f s) (sb f n) (sb f D) (sb f t) (sb f A).
Proof. unfold test;cbn [subst_formula];rewrite ArithmeticFusedInsertionPaths.node_sub,ArithmeticFusedScopedVariable.value_sub;reflexivity. Qed.
Lemma node_ren P x f:rename_formula f (at_node P x)=at_node (W.ren f P) (rn f x).
Proof. unfold at_node;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,test_ren,ArithmeticFusedInsertionPaths.limit_ren,W.ren_up,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma node_sub P x f:subst_formula f (at_node P x)=at_node (W.sub f P) (sb f x).
Proof. unfold at_node;rewrite ArithmeticUniversalBlocks.block_subst,test_sub,ArithmeticFusedInsertionPaths.limit_sub,W.sub_up,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma property_ren P f:rename_formula (lift_rename f) (property P)=property (W.ren f P) .
Proof. unfold property;rewrite node_ren;f_equal;exact (W.ren_up 1 P f). Qed.
Lemma property_inst P x:inst x (property P)=at_node P x.
Proof. unfold property,inst;rewrite node_sub,ArithmeticFusedFutureGuardedFrame.parameters_inst;reflexivity. Qed.
Lemma property_bounded P:bounded (property P).
Proof. apply alls_bounded,bounded_imp;[constructor|apply ArithmeticFusedScopedVariable.value_bounded]. Qed.
Definition introduce_value G P s n D t A (v:derives G (value P n D t A)) :
  derives G (at_node P (ArithmeticFusedInsertionPaths.node s n D t A)).
Proof.
  pose proof (push 5 (ArithmeticFusedInsertionPaths.limit P) G _ v) as shifted;unfold raise in shifted;rewrite ArithmeticFusedScopedVariable.value_ren in shifted.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
  match goal with |- derives (?e::?J) _ => pose proof (here J e) as same end.
  unfold up in same;rewrite ArithmeticFusedInsertionPaths.node_ren in same.
  pose (src:=[up 5 s;up 5 n;up 5 D;up 5 t;up 5 A]). pose (dst:=[Var 4;Var 3;Var 2;Var 1;Var 0]).
  pose proof (ArithmeticCallArguments.tuple_argument src dst _ 1 same) as en.
  pose proof (ArithmeticCallArguments.tuple_argument src dst _ 2 same) as ed.
  pose proof (ArithmeticCallArguments.tuple_argument src dst _ 3 same) as et.
  pose proof (ArithmeticCallArguments.tuple_argument src dst _ 4 same) as ea.
  eapply ArithmeticFusedScopedVariable.transport;[exact en|exact ed|exact et|exact ea|apply under;exact shifted].
Defined.
Definition extract G P s n D t A (fit:derives G (Le (ArithmeticFusedInsertionPaths.node s n D t A) (ArithmeticFusedInsertionPaths.limit P)))
  (h:derives G (at_node P (ArithmeticFusedInsertionPaths.node s n D t A))) : derives G (value P n D t A).
Proof.
  pose (f:=fun i=>match i with 0=>A|1=>t|2=>D|3=>n|_=>s end).
  assert (hb:forall i,i<5->derives G (Le (f i) (ArithmeticFusedInsertionPaths.limit P))).
  { intros [|[|[|[|[|i]]]]] hi;try lia;unfold f.
    all: eapply transitive;[|exact fit];
    first [exact (ArithmeticCallBounds.field 0 [s;n;D;t;A] G)|exact (ArithmeticCallBounds.field 1 [s;n;D;t;A] G)
      |exact (ArithmeticCallBounds.field 2 [s;n;D;t;A] G)|exact (ArithmeticCallBounds.field 3 [s;n;D;t;A] G)
      |exact (ArithmeticCallBounds.field 4 [s;n;D;t;A] G)]. }
  pose proof (ArithmeticUniversalBlocks.assigned 5 G _ _ f hb h) as p.
  rewrite test_sub,W.sub_assign,!ArithmeticLocalAssignments.assign_up in p.
  exact (imp_elim _ _ _ p (eq_reflexivity _ _)).
Defined.
Definition preserved G P U (m:derives G (model P))
  (table:derives G (ArithmeticFiniteSets.realizes (property P) U (Succ (ArithmeticFusedInsertionPaths.limit P)))) :
  derives G (H.closed P U).
Proof.
  pose (b:=ArithmeticFusedInsertionPaths.box P). pose (f:=fun j=>11+j).
  pose proof (push 11 b G _ m) as pm;unfold raise in pm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in pm.
  pose proof (push 11 b G _ table) as pu;unfold raise in pu;rewrite ArithmeticFiniteSetActions.realizes_rename,property_ren in pu.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro.
  pose (P':=W.up0 11 P).
  match goal with |- derives ?J _ =>
    pose proof (H.edge J P' (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)
      (under _ _ _ (under _ _ _ (here _ _))) (under _ _ _ (here _ _))) as path0;
    assert (fields:derives J (ArithmeticFiniteSets.realizes (property P') (up 11 U) (Succ (ArithmeticFusedInsertionPaths.limit P')))) by (apply under,under,under;exact pu) end.
  pose proof (ArithmeticFiniteSetActions.use_member _ _ _ _ _ fields (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (and_left _ _ _ path0))) as earlier.
  pose proof (ArithmeticFiniteSetActions.use_member _ _ _ _ _ fields (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (and_left _ _ _ (and_right _ _ _ path0)))) as later.
  rewrite !property_inst in earlier,later.
  pose proof (extract _ P' (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (and_left _ _ _ path0)
     (forward _ _ _ earlier (here _ _))) as previous.
  eapply backward;[exact later|apply introduce_value].
  eapply (ArithmeticFusedScopedVariable.after _ P' (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
    [apply under,under,under;exact pm|exact previous|apply under,here].
Defined.
Definition on_path G P s n D t A x (m:derives G (model P)) (initial:derives G (value P n D t A))
  (p:derives G (H.path P (ArithmeticFusedInsertionPaths.node s n D t A) x)) : derives G (at_node P x).
Proof.
  rewrite <-property_inst;eapply (H.induction _ _ _ _ (property P));[apply property_bounded|exact p| |].
  - rewrite property_inst;apply introduce_value;exact initial.
  - intros J f carry U table;rewrite property_ren in table.
    pose proof (carry _ m) as models;rewrite ArithmeticTypingOffsetSetup.conditions_rename in models.
    exact (preserved J (W.ren f P) U models table).
Defined.
Definition valid G P s n D t A (m:derives G (model P)) (initial:derives G (value P n D t A)):
 derives G (H.validity P (ArithmeticFusedInsertionPaths.node s n D t A)).
Proof.
 pose (b:=ArithmeticFusedInsertionPaths.limit P).
 pose proof (push 5 b G _ m) as pm;unfold raise in pm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in pm.
 pose proof (push 5 b G _ initial) as base;unfold raise in base;rewrite ArithmeticFusedScopedVariable.value_ren in base.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?p::?J) _=>pose proof (here J p) as h end.
 unfold up in h;rewrite ArithmeticFusedInsertionPaths.node_ren in h.
 pose proof (on_path _ (W.up0 5 P) (up 5 s) (up 5 n) (up 5 D) (up 5 t) (up 5 A) _
   (under _ _ _ pm) (under _ _ _ base) h) as invariant.
 eapply ArithmeticFusedScopedVariable.terminal;[apply under;exact pm|].
 exact (extract _ (W.up0 5 P) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)
   (and_left _ _ _ (and_right _ _ _ h)) invariant).
Defined.
Definition from_original G P s n D a A (m:derives G (model P))
 (source:derives G (ArithmeticTypingOffsetOrigin.origin (W.core P) n D (unary StructuralCodes.TVar a) A)):
 derives G (H.validity P (ArithmeticFusedInsertionPaths.node s n D (unary StructuralCodes.TVar a) A)).
Proof. apply valid;[exact m|exact (ArithmeticFusedScopedVariable.from_original _ _ _ _ _ _ m source)]. Defined.
End ArithmeticFusedScopedVariablePaths.
Print Assumptions ArithmeticFusedScopedVariablePaths.on_path.
Print Assumptions ArithmeticFusedScopedVariablePaths.valid.
Print Assumptions ArithmeticFusedScopedVariablePaths.from_original.
