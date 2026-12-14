(** Follow accepted conversion nodes to the original generating application. All code bounds and descent use the literal tree representation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticCheckerRules ArithmeticTreeDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules.
Module ArithmeticTypedSourceApplicationOrigin.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.

Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.

Import StructuralCodes ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticTreeCodes.ArithmeticTreeCodes.
Import ArithmeticTypedSourceTreeViews.ArithmeticTypedSourceTreeViews ArithmeticCheckerRules.ArithmeticCheckerRules.
Import ArithmeticTypedSourceApplicationRules.ArithmeticTypedSourceApplicationRules.
Definition evidence p A B T n:=And (fact (p 1) (Succ (p 0)) Substitute [Zero;p 5;B;T])
 (And (fact (p 1) (Succ (p 0)) Natural [p 2;n])
 (And (fact (p 1) (Succ (p 0)) Scope [n;A]) (fact (p 1) (Succ (p 0)) Scope [Succ n;B]))).
Definition point p A B T n x y:=And (Le (Succ x) (p 6)) (And (Le (Succ y) (p 6))
 (And (fact (p 1) (Succ (p 0)) Tree [x;funjud p A B]) (And (fact (p 1) (Succ (p 0)) Tree [y;argjud p A]) (And (Le T (p 6)) (evidence p A B T n))))).
Definition origin p:=ArithmeticBoundedQuantifierBlocks.exists_block 6 (p 0)
 (point (fun i=>up 6 (p i)) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_rename p A B T n x y f : rename_formula f (point p A B T n x y)=point (fun j=>rename_term f (p j))
 (rename_term f A) (rename_term f B) (rename_term f T) (rename_term f n) (rename_term f x) (rename_term f y).
Proof. unfold point,evidence,funjud,argjud;cbn [rename_formula rename_term];rewrite !fact_rename;cbn [map rename_term];
 rewrite !tj_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma point_subst p A B T n x y f : subst_formula f (point p A B T n x y)=point (fun j=>subst_term f (p j))
 (subst_term f A) (subst_term f B) (subst_term f T) (subst_term f n) (subst_term f x) (subst_term f y).
Proof. unfold point,evidence,funjud,argjud;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma origin_rename p f : rename_formula f (origin p)=origin (fun j=>rename_term f (p j)).
Proof. unfold origin;rewrite block_rename,point_rename;unfold point,evidence,funjud,argjud;rewrite !up_rename;reflexivity. Qed.
Lemma origin_subst p f : subst_formula f (origin p)=origin (fun j=>subst_term f (p j)).
Proof. unfold origin;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst;unfold point,evidence,funjud,argjud;rewrite !lifted_up;reflexivity. Qed.
Definition below G x y c (E:derives G (Eq (pair_term x y) c)) : derives G (And (Le (Succ x) c) (Le (Succ y) c)).
Proof. apply and_intro;eapply right_equality;[exact E|apply ArithmeticPairDeductions.left_bound|exact E|apply ArithmeticPairDeductions.right_bound]. Defined.
Definition field_bound G V R op xs i (D:derives G (fact R (Succ V) op xs)) : derives G (Le (nth i xs Zero) V).
Proof. apply reflects;exact (ArithmeticCheckerFacts.field_bound G R (Succ V) op xs i D). Defined.
Definition make_origin G p A B T n x y (BX:derives G (Le (Succ x) (p 6))) (BY:derives G (Le (Succ y) (p 6)))
 (XF:derives G (fact (p 1) (Succ (p 0)) Tree [x;funjud p A B])) (YU:derives G (fact (p 1) (Succ (p 0)) Tree [y;argjud p A]))
 (BT:derives G (Le T (p 6))) (E:derives G (evidence p A B T n)) : derives G (origin p).
Proof.
 pose proof (and_left _ _ _ E) as SU;pose proof (and_right _ _ _ (and_right _ _ _ E)) as SC.
 eapply (ArithmeticWitnessAssignments.witnesses _ 6 _ _ (fun i=>match i with 0=>y|1=>x|2=>n|3=>T|4=>B|_=>A end)).
 - intros [|[|[|[|[|[|i]]]]]] Hi;try lia.
   + exact (field_bound _ _ _ _ _ 0 YU).
   + exact (field_bound _ _ _ _ _ 0 XF).
   + exact (field_bound _ _ _ _ _ 0 (and_left _ _ _ SC)).
   + exact (field_bound _ _ _ _ _ 3 SU).
   + exact (field_bound _ _ _ _ _ 1 (and_right _ _ _ SC)).
   + exact (field_bound _ _ _ _ _ 1 (and_left _ _ _ SC)).
 - rewrite point_subst;unfold point,evidence,funjud,argjud;rewrite !assign_up.
   apply and_intro;[exact BX|apply and_intro;[exact BY|apply and_intro;[exact XF|apply and_intro;[exact YU|apply and_intro;[exact BT|exact E]]]]].
Defined.
Definition depth_goal p c T:=Imp (fact (p 1) (Succ (p 0)) Tree [c;appjud p T]) (Imp (Le c (p 6)) (origin p)).
Definition at_code p c:=ArithmeticBoundedQuantifierBlocks.alls 1 (p 0) (depth_goal (fun j=>up 1 (p j)) (up 1 c) (Var 0)).
Definition property p:=at_code (fun j=>shift_term (p j)) (Var 0).
Lemma depth_goal_rename p c T f : rename_formula f (depth_goal p c T)=depth_goal (fun j=>rename_term f (p j)) (rename_term f c) (rename_term f T).
Proof. unfold depth_goal;cbn [rename_formula];rewrite fact_rename,origin_rename;cbn [map rename_term];rewrite appjud_rename;reflexivity. Qed.
Lemma depth_goal_subst p c T f : subst_formula f (depth_goal p c T)=depth_goal (fun j=>subst_term f (p j)) (subst_term f c) (subst_term f T).
Proof. unfold depth_goal;cbn [subst_formula];rewrite fact_subst,origin_subst;reflexivity. Qed.
Lemma at_rename p c f : rename_formula f (at_code p c)=at_code (fun j=>rename_term f (p j)) (rename_term f c).
Proof. unfold at_code;rewrite all_block_rename,depth_goal_rename,up_rename;unfold depth_goal,origin,point,evidence,appjud,argjud,funjud;rewrite !up_rename;reflexivity. Qed.
Lemma at_subst p c f : subst_formula f (at_code p c)=at_code (fun j=>subst_term f (p j)) (subst_term f c).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,depth_goal_subst,lifted_up;unfold depth_goal,origin,point,evidence,appjud,argjud,funjud;rewrite !lifted_up;reflexivity. Qed.
Lemma property_inst p c : inst c (property p)=at_code p c.
Proof. unfold property,inst;rewrite at_subst;unfold at_code,depth_goal,origin,point,evidence,appjud,argjud,funjud;rewrite !instantiate_shift_term;reflexivity. Qed.
Lemma property_rename p f : rename_formula (lift_rename f) (property p)=property (fun j=>rename_term f (p j)).
Proof. unfold property;rewrite at_rename;unfold at_code,depth_goal,origin,point,evidence,appjud,argjud,funjud;rewrite !rename_shift;reflexivity. Qed.
Lemma past_property p : past (property p)=before (property (fun j=>shift_term (p j))) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Lemma property_bounded p : bounded (property p).
Proof. apply alls_bounded,bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply exists_bounded]].
 repeat first [apply fact_bounded|apply bounded_and|constructor]. Qed.
Definition classifier_bound G p c T (H:derives G (fact (p 1) (Succ (p 0)) Tree [c;appjud p T])) : derives G (Le T (p 0)).
Proof.
 eapply transitive;[|exact (field_bound _ _ _ _ _ 1 H)].
 unfold appjud,tj,unary;do 3 (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|]).
 apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound.
Defined.
Definition at_value G p c T (D:derives G (at_code p c)) (H:derives G (fact (p 1) (Succ (p 0)) Tree [c;appjud p T]))
 (BC:derives G (Le c (p 6))) : derives G (origin p).
Proof.
 pose proof (ArithmeticUniversalBlocks.assigned 1 G (p 0) _ (fun _=>T) (fun _ _=>classifier_bound G p c T H) D) as Q.
 rewrite depth_goal_subst,assign_up in Q;unfold depth_goal,origin,point,evidence,appjud,argjud,funjud in Q;rewrite !assign_up in Q.
 exact (imp_elim _ _ _ (imp_elim _ _ _ Q H) BC).
Defined.
Definition use_prior G p c x T (P:derives G (before (property p) c)) (H:derives G (fact (p 1) (Succ (p 0)) Tree [x;appjud p T]))
 (BX:derives G (Le (Succ x) c)) (BC:derives G (Le c (p 6))) : derives G (origin p).
Proof.
 pose proof (use_row G _ c x P BX) as D;rewrite property_inst in D.
 eapply at_value;[exact D|exact H|eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact BX|exact BC]].
Defined.
Lemma evidence_rename p A B T n f : rename_formula f (evidence p A B T n)=
 evidence (fun j=>rename_term f (p j)) (rename_term f A) (rename_term f B) (rename_term f T) (rename_term f n).
Proof. unfold evidence;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma funjud_rename p A B f : rename_term f (funjud p A B)=funjud (fun j=>rename_term f (p j)) (rename_term f A) (rename_term f B).
Proof. unfold funjud;rewrite tj_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma argjud_rename p A f : rename_term f (argjud p A)=argjud (fun j=>rename_term f (p j)) (rename_term f A).
Proof. unfold argjud;rewrite tj_rename;reflexivity. Qed.
Ltac lift_bound_maps := cbn [rename_formula rename_term map].
Definition second_child G p A B T n x rs
 (MR:derives G (model (p 0) (p 1) (Succ (p 0)))) (E:derives G (evidence p A B T n))
 (BT:derives G (Le T (p 6))) (BX:derives G (Le (Succ x) (p 6))) (BR:derives G (Le rs (p 6)))
 (HX:derives G (fact (p 1) (Succ (p 0)) Tree [x;funjud p A B]))
 (HR:derives G (fact (p 1) (Succ (p 0)) Children [rs;codes [argjud p A]])) : derives G (origin p).
Proof.
 pose proof (unpack_head G (p 0) (p 1) rs (argjud p A) (codes []) MR HR) as Z.
 pose proof (push 2 (p 0) G _ BT) as PT.
 pose proof (push 2 (p 0) G _ E) as PE;unfold raise in PE;rewrite evidence_rename in PE.
 pose proof (push 2 (p 0) G _ BX) as PX.
 pose proof (push 2 (p 0) G _ BR) as PR.
 pose proof (push 2 (p 0) G _ HX) as PH;unfold raise in PH;rewrite fact_rename in PH;cbn [map rename_term] in PH;rewrite funjud_rename in PH.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact Z];unfold raise;rewrite origin_rename.
 eapply make_origin;[apply under;exact PX| |apply under;exact PH| |apply under;exact PT|apply under;exact PE].
 - eapply transitive;[|apply under;exact PR]. eapply right_equality;[eapply and_left;apply here|apply ArithmeticPairDeductions.left_bound].
 - eapply and_left;eapply and_right;apply here.
Defined.
Definition first_child G p cs A B T n (MR:derives G (model (p 0) (p 1) (Succ (p 0))))
 (E:derives G (evidence p A B T n)) (BT:derives G (Le T (p 6))) (BC:derives G (Le cs (p 6)))
 (HC:derives G (fact (p 1) (Succ (p 0)) Children [cs;codes [funjud p A B;argjud p A]])) : derives G (origin p).
Proof.
 pose proof (unpack_head G (p 0) (p 1) cs (funjud p A B) (codes [argjud p A]) MR HC) as Z.
 pose proof (push 2 (p 0) G _ MR) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 2 (p 0) G _ BT) as PT.
 pose proof (push 2 (p 0) G _ E) as PE;unfold raise in PE;rewrite evidence_rename in PE.
 pose proof (push 2 (p 0) G _ BC) as PB.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact Z];unfold raise;rewrite origin_rename.
 eapply (second_child _ (fun j=>up 2 (p j)) (up 2 A) (up 2 B) (up 2 T) (up 2 n) (Var 1) (Var 0));
 [apply under;exact PM|apply under;exact PE|apply under;exact PT| | |eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here].
 - eapply transitive;[|apply under;exact PB];eapply right_equality;[eapply and_left;apply here|apply ArithmeticPairDeductions.left_bound].
 - eapply transitive;[|apply under;exact PB];apply ArithmeticCallBounds.forget_successor;eapply right_equality;[eapply and_left;apply here|apply ArithmeticPairDeductions.right_bound].
Defined.
Definition generating G p cs T js (MR:derives G (model (p 0) (p 1) (Succ (p 0))))
 (C:derives G (fact (p 1) (Succ (p 0)) Children [cs;js])) (BT:derives G (Le T (p 6))) (BC:derives G (Le cs (p 6)))
 (K:derives G (app_keys p T js)) : derives G (origin p).
Proof.
 pose proof (push 3 (p 0) G _ MR) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 3 (p 0) G _ C) as PC;unfold raise in PC;rewrite fact_rename in PC.
 pose proof (push 3 (p 0) G _ BC) as PB.
 pose proof (push 3 (p 0) G _ BT) as PT.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact K];unfold raise;rewrite origin_rename.
 eapply (first_child _ (fun j=>up 3 (p j)) (up 3 cs) (Var 2) (Var 1) (up 3 T) (Var 0));
 [apply under;exact PM|eapply and_right;apply here|apply under;exact PT|apply under;exact PB|].
 eapply two_equal;[apply eq_reflexivity|apply symmetry;eapply and_left;apply here|apply under;exact PC].
Defined.
Definition recurse_first G p c cs A js (MR:derives G (model (p 0) (p 1) (Succ (p 0))))
 (P:derives G (before (property p) c)) (BC:derives G (Le c (p 6))) (BS:derives G (Le cs c))
 (C:derives G (fact (p 1) (Succ (p 0)) Children [cs;pair_term (appjud p A) js])) : derives G (origin p).
Proof.
 pose proof (unpack_head G (p 0) (p 1) cs (appjud p A) js MR C) as Z.
 pose proof (push 2 (p 0) G _ P) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 2 (p 0) G _ BC) as PB.
 pose proof (push 2 (p 0) G _ BS) as PS.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact Z];unfold raise;rewrite origin_rename.
 eapply (use_prior _ (fun j=>up 2 (p j)) (up 2 c) (Var 1) (up 2 A));
 [apply under;exact PP|eapply and_left;eapply and_right;apply here| |apply under;exact PB].
 eapply transitive;[|apply under;exact PS]. eapply right_equality;[eapply and_left;apply here|apply ArithmeticPairDeductions.left_bound].
Defined.
Definition converting G p c cs T js (MR:derives G (model (p 0) (p 1) (Succ (p 0))))
 (P:derives G (before (property p) c)) (BC:derives G (Le c (p 6))) (BS:derives G (Le cs c))
 (C:derives G (fact (p 1) (Succ (p 0)) Children [cs;js])) (K:derives G (conv_keys p T js)) : derives G (origin p).
Proof.
 pose proof (push 2 (p 0) G _ P) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 2 (p 0) G _ BC) as PB.
 pose proof (push 2 (p 0) G _ BS) as PS.
 pose proof (push 2 (p 0) G _ MR) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 2 (p 0) G _ C) as PC;unfold raise in PC;rewrite fact_rename in PC.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact K];unfold raise;rewrite origin_rename.
 eapply (recurse_first _ (fun j=>up 2 (p j)) (up 2 c) (up 2 cs) (Var 1) (codes [eqjud (fun j=>up 2 (p j)) (Var 1) (up 2 T) (Var 0)]));
 [apply under;exact PM|apply under;exact PP|apply under;exact PB|apply under;exact PS|].
 eapply two_equal;[apply eq_reflexivity|apply symmetry;apply here|apply under;exact PC].
Defined.
Definition inspect G p c T r cs js (MR:derives G (model (p 0) (p 1) (Succ (p 0))))
 (P:derives G (before (property p) c)) (BC:derives G (Le c (p 6)))
 (Z:derives G (node_point (p 0) (p 1) c (appjud p T) r cs js)) : derives G (origin p).
Proof.
 assert (BS:derives G (Le cs c)).
 { apply ArithmeticCallBounds.forget_successor;eapply right_equality;[eapply and_left;exact Z|].
   eapply transitive;[apply ArithmeticPairDeductions.right_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. }
 assert (BT:derives G (Le T (p 6))).
 { eapply transitive;[|exact BC]. eapply right_equality;[eapply and_left;exact Z|].
   eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound].
   unfold appjud,tj,unary;do 3 (eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]).
   apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound. }
 pose proof (and_right _ _ _ (and_right _ _ _ Z)) as HC.
 eapply or_elim;[eapply ArithmeticTypedSourceApplicationRules.invert;[exact MR|eapply and_left;eapply and_right;exact Z]| |].
 - eapply generating;[apply under;exact MR|apply under;exact HC|apply under;exact BT|apply under;eapply transitive;[exact BS|exact BC]|apply here].
 - eapply converting;[apply under;exact MR|apply under;exact P|apply under;exact BC|apply under;exact BS|apply under;exact HC|apply here].
Defined.
Definition code_step G p c T (MR:derives G (model (p 0) (p 1) (Succ (p 0))))
 (P:derives G (before (property p) c)) (BC:derives G (Le c (p 6)))
 (D:derives G (fact (p 1) (Succ (p 0)) Tree [c;appjud p T])) : derives G (origin p).
Proof.
 pose proof (unpack_node G (p 0) (p 1) c (appjud p T) MR D) as Z.
 pose proof (push 3 (p 0) G _ P) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 3 (p 0) G _ BC) as PB.
 pose proof (push 3 (p 0) G _ MR) as PM;unfold raise in PM;rewrite model_rename in PM.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact Z];unfold raise;rewrite origin_rename.
 eapply (inspect _ (fun j=>up 3 (p j)) (up 3 c) (up 3 T) (Var 2) (Var 1) (Var 0));
 [apply under;exact PM|apply under;exact PP|apply under;exact PB|apply here].
Defined.
Definition stage G p c (MR:derives G (model (p 0) (p 1) (Succ (p 0)))) (P:derives G (before (property p) c)) :
 derives G (at_code p c).
Proof.
 pose proof (push 1 (p 0) G _ P) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 1 (p 0) G _ MR) as PM;unfold raise in PM;rewrite model_rename in PM.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply (code_step _ (fun j=>up 1 (p j)) (up 1 c) (Var 0));
 [do 2 apply under;exact PM|do 2 apply under;exact PP|apply here|apply under,here].
Defined.
Definition all_codes G p (MR:derives G (model (p 0) (p 1) (Succ (p 0)))) : derives G (All (property p)).
Proof.
 apply course_of_values;[apply property_bounded|].
 pose proof (renaming _ _ S MR) as PM;rewrite model_rename in PM.
 apply all_intro,imp_intro;eapply stage;[apply under;exact PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property p)) end;apply here.
Defined.
Definition fields (V R d D f u c:term) (i:nat) :=match i with 0=>V|1=>R|2=>d|3=>D|4=>f|5=>u|_=>c end.
Theorem application G V R d D f u c T (MR:derives G (model V R (Succ V)))
 (H:derives G (fact R (Succ V) Tree [c;tj d D (binary TApp f u) T])) :
 derives G (origin (fields V R d D f u c)).
Proof.
 pose (p:=fields V R d D f u c).
 pose proof (all_elim _ _ c (all_codes G p MR)) as P;rewrite property_inst in P.
 eapply (at_value G p c T);[exact P|exact H|apply reflexive].
Qed.
Definition sentence:=ArithmeticQuantifierBlocks.alls 8
 (let V:=Var 7 in let R:=Var 6 in let d:=Var 5 in let D:=Var 4 in let f:=Var 3 in let u:=Var 2 in let c:=Var 1 in let T:=Var 0 in
 Imp (model V R (Succ V)) (Imp (fact R (Succ V) Tree [c;tj d D (binary TApp f u) T]) (origin (fields V R d D f u c)))).
Theorem universal : derives [] sentence.
Proof. do 8 apply all_intro;do 2 apply imp_intro;eapply application;[apply under,here|apply here]. Qed.
End ArithmeticTypedSourceApplicationOrigin.
Print Assumptions ArithmeticTypedSourceApplicationOrigin.all_codes.
Print Assumptions ArithmeticTypedSourceApplicationOrigin.application.
Print Assumptions ArithmeticTypedSourceApplicationOrigin.universal.
