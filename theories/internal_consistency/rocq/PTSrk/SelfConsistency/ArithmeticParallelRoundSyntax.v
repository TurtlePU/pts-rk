(** A history stores the final term at digit zero and the input at digit r.
    Row k is the literal pass from digit k+1 to digit k in the single joint table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticInductionSyntax ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax ArithmeticWitnessAssignments
 ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticTermTowerBounds ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticParallelPassBounds
 ArithmeticParallelRoundResources ArithmeticNormalHistorySyntax ArithmeticNormalHistoryConstructors ArithmeticSourceModelWitnesses ArithmeticQuantifierBlocks
 ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticParallelRoundSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticParallelPassBounds.ArithmeticParallelPassBounds ArithmeticParallelRoundResources.ArithmeticParallelRoundResources.
Record parameters:=Parameters {height:term; maximum:term; base:term; tower:term; depth:term; syntax:term; graph:term}.
Definition map_fields f P:=Parameters (f (height P)) (f (maximum P)) (f (base P)) (f (tower P)) (f (depth P)) (f (syntax P)) (f (graph P)).
Local Abbreviation ren f:=(map_fields (rename_term f)).
Local Abbreviation sub f:=(map_fields (subst_term f)).
Definition up_fields k:=ren (fun j=>k+j).
Lemma up_ren P k f:ren (ArithmeticClauseRenaming.lift_many k f) (up_fields k P)=up_fields k (ren f P).
Proof. destruct P;unfold up_fields,map_fields;cbn;f_equal;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma up_sub P k f:sub (ArithmeticGroundHornSyntax.lifts k f) (up_fields k P)=up_fields k (sub f P).
Proof. destruct P;unfold up_fields,map_fields;cbn;f_equal;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma assign_up P k a:sub (ArithmeticLocalAssignments.assign k a) (up_fields k P)=P.
Proof. destruct P;unfold up_fields,map_fields;cbn;f_equal;apply ArithmeticLocalAssignments.assign_up. Qed.
Lemma one_ren P f:ren (lift_rename f) (ren Datatypes.S P)=ren Datatypes.S (ren f P).
Proof. destruct P;unfold map_fields;cbn;f_equal;apply rename_shift. Qed.
Lemma one_inst P t:sub (replace_zero t) (ren Datatypes.S P)=P.
Proof. destruct P;unfold map_fields;cbn;f_equal;apply instantiate_shift_term. Qed.
Lemma one_next P:sub next_subst (ren Datatypes.S P)=ren Datatypes.S P.
Proof. destruct P;unfold map_fields;cbn;f_equal;apply next_shift. Qed.
Definition segment P:=ArithmeticTowerSyntax.segment (height P) (maximum P) (base P) (tower P).
Definition in_scope P x:=fact (syntax P) (Succ (scopes (maximum P))) Scope [depth P;x].
Definition input P r j w x:=And (Le (last j r) (height P)) (And (ArithmeticBoundedDigits.digitF (tower P) (base P) j w)
 (And (Le (Add (depth P) x) w) (in_scope P x))).
Definition history P x y r L:=ArithmeticNormalHistorySyntax.history (runs (maximum P)) (graph P) (depth P) x y r L.
Definition storage P:=ArithmeticNormalHistorySyntax.storage (runs (maximum P)).
Definition trace P x r:=exists_block 2 (storage P) (history (up_fields 2 P) (up 2 x) (Var 1) (up 2 r) (Var 0)).
Definition point P r j w x:=Imp (input P r j w x) (trace P x r).
Definition at_round P r:=alls 3 (maximum P) (point (up_fields 3 P) (up 3 r) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_round (ren Datatypes.S P) (Var 0).
Lemma segment_rename P  f:rename_formula f (segment P)=segment (ren f P).
Proof. unfold segment;rewrite ArithmeticTowerRowSyntax.segment_rename;reflexivity. Qed.
Lemma in_scope_rename P x f:rename_formula f (in_scope P x)=in_scope (ren f P) (rename_term f x).
Proof. unfold in_scope;rewrite fact_rename;cbn [map rename_term];rewrite scopes_rename;reflexivity. Qed.
Lemma input_rename P r j w x f:rename_formula f (input P r j w x)=input (ren f P) (rename_term f r) (rename_term f j) (rename_term f w) (rename_term f x).
Proof. unfold input,last;cbn [rename_formula rename_term];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,in_scope_rename;reflexivity. Qed.
Lemma history_rename P x y r L f:rename_formula f (history P x y r L)=history (ren f P) (rename_term f x) (rename_term f y) (rename_term f r) (rename_term f L).
Proof. unfold history;rewrite ArithmeticNormalHistorySyntax.history_rename,runs_rename;reflexivity. Qed.
Lemma storage_rename P  f:rename_term f (storage P)=storage (ren f P).
Proof. unfold storage;rewrite ArithmeticNormalHistorySyntax.storage_rename,runs_rename;reflexivity. Qed.
Lemma trace_rename P x r f:rename_formula f (trace P x r)=trace (ren f P) (rename_term f x) (rename_term f r).
Proof. unfold trace;rewrite ArithmeticBoundedClauseSyntax.block_rename,storage_rename,history_rename,up_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma point_rename P r j w x f:rename_formula f (point P r j w x)=point (ren f P) (rename_term f r) (rename_term f j) (rename_term f w) (rename_term f x).
Proof. unfold point;cbn [rename_formula];rewrite input_rename,trace_rename;reflexivity. Qed.
Lemma at_round_rename P r f:rename_formula f (at_round P r)=at_round (ren f P) (rename_term f r).
Proof. unfold at_round;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_rename,up_ren,ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma segment_subst P  f:subst_formula f (segment P)=segment (sub f P).
Proof. unfold segment;rewrite ArithmeticTowerRowSyntax.segment_subst;reflexivity. Qed.
Lemma in_scope_subst P x f:subst_formula f (in_scope P x)=in_scope (sub f P) (subst_term f x).
Proof. unfold in_scope;rewrite fact_subst;cbn [map subst_term];rewrite scopes_subst;reflexivity. Qed.
Lemma input_subst P r j w x f:subst_formula f (input P r j w x)=input (sub f P) (subst_term f r) (subst_term f j) (subst_term f w) (subst_term f x).
Proof. unfold input,last;cbn [subst_formula subst_term];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_subst,in_scope_subst;reflexivity. Qed.
Lemma history_subst P x y r L f:subst_formula f (history P x y r L)=history (sub f P) (subst_term f x) (subst_term f y) (subst_term f r) (subst_term f L).
Proof. unfold history;rewrite ArithmeticNormalHistorySyntax.history_subst,runs_subst;reflexivity. Qed.
Lemma storage_subst P  f:subst_term f (storage P)=storage (sub f P).
Proof. unfold storage;rewrite ArithmeticNormalHistorySyntax.storage_subst,runs_subst;reflexivity. Qed.
Lemma trace_subst P x r f:subst_formula f (trace P x r)=trace (sub f P) (subst_term f x) (subst_term f r).
Proof. unfold trace;rewrite ArithmeticGroundHornSyntax.block_subst,storage_subst,history_subst,up_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma point_subst P r j w x f:subst_formula f (point P r j w x)=point (sub f P) (subst_term f r) (subst_term f j) (subst_term f w) (subst_term f x).
Proof. unfold point;cbn [subst_formula];rewrite input_subst,trace_subst;reflexivity. Qed.
Lemma at_round_subst P r f:subst_formula f (at_round P r)=at_round (sub f P) (subst_term f r).
Proof. unfold at_round;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_sub,ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma property_inst P r:inst r (property P)=at_round P r.
Proof. unfold property,inst;rewrite at_round_subst,one_inst;reflexivity. Qed.
Lemma property_next P:subst_formula next_subst (property P)=at_round (ren Datatypes.S P) (Succ (Var 0)).
Proof. unfold property;rewrite at_round_subst,one_next;reflexivity. Qed.
Lemma property_bounded P:bounded (property P).
Proof. unfold property,at_round,point,input,trace;apply alls_bounded,bounded_imp;[apply bounded_and;[constructor|apply bounded_and;[apply ArithmeticBoundedDigits.digit_bounded|apply bounded_and;[constructor|apply fact_bounded]]]|apply exists_bounded,ArithmeticNormalHistorySyntax.history_bounded]. Qed.
Definition value (j w x:term) (z:nat):=match z with 0=>x|1=>w|_=>j end.
Definition apply_round G P r j w x (I:derives G (at_round P r)) (H:derives G (input P r j w x)) (B:forall z,z<3->derives G (Le (value j w x z) (maximum P))):
 derives G (trace P x r).
Proof. pose proof (ArithmeticUniversalBlocks.assigned 3 G (maximum P) _ (value j w x) B I) as F;rewrite point_subst,assign_up,ArithmeticLocalAssignments.assign_up in F;exact (imp_elim _ _ _ F H). Defined.
Definition pack G P x y r L (Y:derives G (Le y (storage P))) (H:derives G (history P x y r L)):derives G (trace P x r).
Proof. eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>L|_=>y end));[intros [|[|i]] I;[eapply ArithmeticNormalHistoryConstructors.table_storage;exact H|exact Y|lia]|].
 rewrite history_subst,assign_up,!ArithmeticLocalAssignments.assign_up;exact H. Defined.
End ArithmeticParallelRoundSyntax.
Print Assumptions ArithmeticParallelRoundSyntax.property_bounded.
