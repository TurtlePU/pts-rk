(** An intermediate sweep digit is paid by its local tower row, including its binder depth. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseRenaming ArithmeticTreeDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticDigitSubstitution ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticCallBounds
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticParallelRoundResources ArithmeticParallelPassBounds
 ArithmeticNormalHistoryNodeSyntax ArithmeticNormalHistoryTraversal ArithmeticTowerRowSyntax ArithmeticTreeCodes ArithmeticNormalHistorySyntax ArithmeticParallelRoundStep
 ArithmeticParallelPassShared ArithmeticParallelPassData ArithmeticParallelPassFunctionality ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum
 ArithmeticFusedZeroFrameWitnesses ArithmeticTermTowerBounds ArithmeticFactTransport.
Module ArithmeticTypedSourceParallelDigitSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution.
Local Abbreviation last:=ArithmeticParallelRoundResources.last.
Local Abbreviation scopes:=ArithmeticParallelPassBounds.scopes.
Record config:=Config {maximum:term;syn:term;depth:term;digits:term;carrier:term;target:term;offset:term;value:term;cap:term;base:term;tower:term;length:term}.
Definition maps f P:=Config (f (maximum P)) (f (syn P)) (f (depth P)) (f (digits P)) (f (carrier P)) (f (target P))
 (f (offset P)) (f (value P)) (f (cap P)) (f (base P)) (f (tower P)) (f (length P)).
Local Abbreviation ren f:=(maps (rename_term f)).
Local Abbreviation sub f:=(maps (subst_term f)).
Lemma up_ren P k f:ren (ArithmeticClauseRenaming.lift_many k f) (ren (fun i=>k+i) P)=ren (fun i=>k+i) (ren f P).
Proof. destruct P;unfold maps;cbn;f_equal;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma up_sub P k f:sub (ArithmeticGroundHornSyntax.lifts k f) (ren (fun i=>k+i) P)=ren (fun i=>k+i) (sub f P).
Proof. destruct P;unfold maps;cbn;f_equal;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma assign_up P k a:sub (ArithmeticLocalAssignments.assign k a) (ren (fun i=>k+i) P)=P.
Proof. destruct P;unfold maps;cbn;f_equal;apply ArithmeticLocalAssignments.assign_up. Qed.
Lemma one P u:sub (replace_zero u) (ren Datatypes.S P)=P.
Proof. destruct P;unfold maps;cbn;f_equal;apply instantiate_shift_term. Qed.
Lemma onward P:sub next_subst (ren Datatypes.S P)=ren Datatypes.S P.
Proof. destruct P;unfold maps;cbn;f_equal;apply next_shift. Qed.
Definition scope P x:=ArithmeticCheckerFacts.fact (syn P) (Succ (scopes (maximum P))) ArithmeticCheckerProgram.Scope [depth P;x].
Definition fits P u w:=And (Le (Add (depth P) u) w) (scope P u).
Definition point P i j w u:=Imp (Eq (last j i) (target P)) (Imp (Le (Add (offset P) i) (length P))
 (Imp (digitF (tower P) (base P) j w) (Imp (digitF (digits P) (Succ (carrier P)) (Add (offset P) i) u)
 (Imp (fits P u w) (fits P (value P) (cap P)))))).
Definition domain P:=Add (maximum P) (Exp (Succ (carrier P))).
Definition at_round P i:=alls 3 (domain P) (point (ren (fun n=>3+n) P) (up 3 i) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_round (ren Datatypes.S P) (Var 0).
Lemma fits_rename P u w f:rename_formula f (fits P u w)=fits (ren f P) (rename_term f u) (rename_term f w).
Proof. unfold fits,scope;cbn [rename_formula rename_term];rewrite ArithmeticCheckerFacts.fact_rename;cbn [rename_term map];rewrite ArithmeticParallelPassBounds.scopes_rename;reflexivity. Qed.
Lemma fits_subst P u w f:subst_formula f (fits P u w)=fits (sub f P) (subst_term f u) (subst_term f w).
Proof. unfold fits,scope;cbn [subst_formula subst_term];rewrite ArithmeticCheckerFacts.fact_subst;cbn [subst_term map];rewrite ArithmeticParallelPassBounds.scopes_subst;reflexivity. Qed.
Lemma point_rename P i j w u f:rename_formula f (point P i j w u)=point (ren f P) (rename_term f i) (rename_term f j) (rename_term f w) (rename_term f u).
Proof. unfold point,last;cbn [rename_formula rename_term];rewrite !bounded_digit_rename,!fits_rename;reflexivity. Qed.
Lemma point_subst P i j w u f:subst_formula f (point P i j w u)=point (sub f P) (subst_term f i) (subst_term f j) (subst_term f w) (subst_term f u).
Proof. unfold point,last;cbn [subst_formula subst_term];rewrite !bounded_digit_subst,!fits_subst;reflexivity. Qed.
Lemma at_rename P i f:rename_formula f (at_round P i)=at_round (ren f P) (rename_term f i).
Proof. unfold at_round;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_rename,up_ren,ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma at_subst P i f:subst_formula f (at_round P i)=at_round (sub f P) (subst_term f i).
Proof. unfold at_round;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_sub,ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma property_inst P i:inst i (property P)=at_round P i.
Proof. unfold property,inst;rewrite at_subst,one;reflexivity. Qed.
Lemma property_next P:subst_formula next_subst (property P)=at_round (ren Datatypes.S P) (Succ (Var 0)).
Proof. unfold property;rewrite at_subst,onward;reflexivity. Qed.
Lemma property_bounded P:bounded (property P).
Proof. unfold property,at_round,point,fits,scope;apply alls_bounded;repeat first [apply bounded_imp|apply bounded_and|apply digit_bounded|apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Definition use_round G P i j w u (H:derives G (at_round P i)) (J:derives G (Le j (maximum P)))
 (W:derives G (Le w (maximum P))) (D:derives G (digitF (digits P) (Succ (carrier P)) (Add (offset P) i) u)):derives G (point P i j w u).
Proof.
 pose (a:=(fun z:nat=>match z with 0=>u|1=>w|_=>j end)).
 assert (B:forall z,z<3->derives G (Le (a z) (domain P))).
 { intros [|[|z]] Z;unfold a,domain;[eapply transitive;[eapply ArithmeticNormalHistoryNodeSyntax.digit_range;exact D|apply ArithmeticDigitBounds.extend_left]|
 eapply transitive;[exact W|apply ArithmeticAdditionCancellation.extend_right]|eapply transitive;[exact J|apply ArithmeticAdditionCancellation.extend_right]]. }
 pose proof (ArithmeticUniversalBlocks.assigned 3 G (domain P) _ a B H) as A;rewrite point_subst,assign_up,ArithmeticLocalAssignments.assign_up in A;exact A.
Defined.
Definition transfer G P u v w c (E:derives G (Eq u v)) (W:derives G (Eq w c)) (F:derives G (fits P u w)):derives G (fits P v c).
Proof. apply and_intro;[eapply right_equality;[exact W|eapply left_equality;[apply addition_right;exact E|eapply and_left;exact F]]|
 eapply (ArithmeticFactTransport.transport _ _ _ _ [depth P;u] [depth P;v]);[split;[apply eq_reflexivity|split;[exact E|exact tt]]|eapply and_right;exact F]]. Defined.
Definition zero_point G P j w u (TD:derives G (digitF (tower P) (base P) (target P) (cap P)))
 (LD:derives G (digitF (digits P) (Succ (carrier P)) (offset P) (value P)))
 (J:derives G (Eq (last j Zero) (target P))) (D:derives G (digitF (tower P) (base P) j w))
 (V:derives G (digitF (digits P) (Succ (carrier P)) (Add (offset P) Zero) u)) (F:derives G (fits P u w)):derives G (fits P (value P) (cap P)).
Proof.
 eapply transfer;[eapply ArithmeticTowerRowSyntax.digit_unique;[eapply ArithmeticTowerRowSyntax.digit_index;[apply arithmetic,addition_zero|exact V]|exact LD]|
 eapply ArithmeticTowerRowSyntax.digit_unique;[eapply ArithmeticTowerRowSyntax.digit_index;[|exact D];eapply ArithmeticEquality.transitivity;[|exact J];apply symmetry;
 eapply ArithmeticEquality.transitivity;[apply addition_right,arithmetic,multiplication_zero|apply arithmetic,addition_zero]|exact TD]|exact F].
Defined.
End ArithmeticTypedSourceParallelDigitSyntax.
Print Assumptions ArithmeticTypedSourceParallelDigitSyntax.use_round.
