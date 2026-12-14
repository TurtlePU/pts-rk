(** Joint bounded induction on the proof code. The two conjuncts cover
    observations and the list of witnesses required by an application. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticStrongInduction ArithmeticGroundHornSyntax
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks
 ArithmeticAdditionOrder ArithmeticCallBounds ArithmeticDiscreteOrder ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticFormulaActions.
From ObserverSubstitution Require Import VariableWitness ShiftResources ShiftLookup PullResources ForwardBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Definition aligned P j k a E F q d:=And (policy P k E F) (reserve P j a F q d).
Definition op (tree:bool):=if tree then Tree else Children.
Definition task P tree d j k a E F t y q:=Imp (old P (op tree) [a;E;t;q;d])
 (Imp (rawf P Shift [k;t;y]) (Imp (aligned P j k a E F q d) (new P (op tree) [a;F;y;q;d]))).
Definition layer P tree d:=ArithmeticBoundedQuantifierBlocks.alls 8 (new_bound P)
 (task (map_terms (up 8) P) tree (up 8 d) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition both P d:=And (layer P true d) (layer P false d).
Definition property P:=both (map_terms sh P) (Var 0).
Definition prior P d:=ArithmeticInductionSyntax.before (property P) d.

Lemma aligned_ren P j k a E F q d f:rename_formula f (aligned P j k a E F q d)=aligned (map_terms (rn f) P) (rn f j) (rn f k) (rn f a) (rn f E) (rn f F) (rn f q) (rn f d).
Proof. unfold aligned;cbn [rename_formula];rewrite reserve_ren,policy_ren;reflexivity. Qed.
Lemma aligned_sub P j k a E F q d f:subst_formula f (aligned P j k a E F q d)=aligned (map_terms (subst_term f) P) (subst_term f j) (subst_term f k) (subst_term f a) (subst_term f E) (subst_term f F) (subst_term f q) (subst_term f d).
Proof. unfold aligned;cbn [subst_formula];rewrite reserve_sub,policy_sub;reflexivity. Qed.
Lemma task_ren P tag d j k a E F t y q f:rename_formula f (task P tag d j k a E F t y q)=task (map_terms (rn f) P) tag (rn f d) (rn f j) (rn f k) (rn f a) (rn f E) (rn f F) (rn f t) (rn f y) (rn f q).
Proof. unfold task,old,new,rawf;cbn [rename_formula];rewrite !fact_rename,aligned_ren;reflexivity. Qed.
Lemma task_sub P tag d j k a E F t y q f:subst_formula f (task P tag d j k a E F t y q)=task (map_terms (subst_term f) P) tag (subst_term f d) (subst_term f j) (subst_term f k) (subst_term f a) (subst_term f E) (subst_term f F) (subst_term f t) (subst_term f y) (subst_term f q).
Proof. unfold task,old,new,rawf;cbn [subst_formula];rewrite !fact_subst,aligned_sub;reflexivity. Qed.
Lemma layer_ren P tag d f:rename_formula f (layer P tag d)=layer (map_terms (rn f) P) tag (rn f d).
Proof. unfold layer;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,task_ren,map_up_ren,ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma layer_sub P tag d f:subst_formula f (layer P tag d)=layer (map_terms (subst_term f) P) tag (subst_term f d).
Proof. unfold layer;rewrite ArithmeticUniversalBlocks.block_subst,task_sub,map_up_sub,ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma both_ren P d f:rename_formula f (both P d)=both (map_terms (rn f) P) (rn f d).
Proof. unfold both;cbn [rename_formula];now rewrite !layer_ren. Qed.
Lemma both_sub P d f:subst_formula f (both P d)=both (map_terms (subst_term f) P) (subst_term f d).
Proof. unfold both;cbn [subst_formula];now rewrite !layer_sub. Qed.
Ltac projections:=cbn [ShiftResources.raw_bound ShiftResources.raw_table ShiftResources.old_bound
 ShiftResources.old_table ShiftResources.new_bound ShiftResources.new_table ShiftResources.pool].
Lemma map_sh P t:map_terms (subst_term (replace_zero t)) (map_terms sh P)=P.
Proof. destruct P;unfold map_terms;projections;now rewrite !instantiate_shift_term. Qed.
Lemma property_ren P f:rename_formula (lift_rename f) (property P)=property (map_terms (rn f) P).
Proof. unfold property;rewrite both_ren;f_equal;destruct P;unfold map_terms;projections;now rewrite !ArithmeticFormulaActions.rename_shift. Qed.
Lemma prior_ren P d f:rename_formula f (prior P d)=prior (map_terms (rn f) P) (rn f d).
Proof. unfold prior;rewrite ArithmeticInductionSyntax.before_rename,property_ren;reflexivity. Qed.
Lemma instance P d:inst d (property P)=both P d.
Proof. unfold inst,property;rewrite both_sub,map_sh;reflexivity. Qed.
Lemma property_bounded P:bounded (property P).
Proof. apply bounded_and;apply ArithmeticBoundedQuantifierBlocks.alls_bounded;
 repeat first [apply bounded_imp|apply fact_bounded|apply bounded_and|apply policy_bounded|apply bounded_le]. Qed.

Definition run_layer G P tag d j k a E F t y q (M:derives G (funded P)) (L:derives G (layer P tag d))
 (O:derives G (old P (op tag) [a;E;t;q;d])) (S0:derives G (rawf P Shift [k;t;y]))
 (A:derives G (aligned P j k a E F q d)):derives G (new P (op tag) [a;F;y;q;d]).
Proof.
 pose (v:=fun i=>nth i [q;y;t;F;E;a;k;j] Zero).
 assert (B:forall i,i<8->derives G (Le (v i) (new_bound P))).
 { pose proof (and_right _ _ _ A) as r.
   pose proof (index_bound _ _ _ _ (and_left _ _ _ r)) as j0.
   assert (p0:derives G (Le (pool P) (new_bound P))) by
     (apply (inside _ _ _ M), (field G (scale P)), reflexive).
   assert (w0:derives G (Le (raw_bound P) (new_bound P))) by (eapply transitive;[component M|exact p0]).
   assert (v0:derives G (Le (old_bound P) (new_bound P))) by (component (and_left _ _ _ M)).
   intros [|[|[|[|[|[|[|[|i]]]]]]]] h;try lia;cbn [v nth].
   all:first [eapply transitive;[exact (old_field _ _ _ _ 3 O)|exact v0]|
     eapply transitive;[exact (raw_field _ _ _ _ 2 S0)|exact w0]|
     eapply transitive;[exact (old_field _ _ _ _ 2 O)|exact v0]|
     exact (inside _ _ _ M (field_at _ _ _ _ j0 (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ r)))))|
     eapply transitive;[exact (old_field _ _ _ _ 1 O)|exact v0]|
     eapply transitive;[exact (old_field _ _ _ _ 0 O)|exact v0]|
     eapply transitive;[exact (raw_field _ _ _ _ 0 S0)|exact w0]|exact (transitive _ _ _ _ j0 p0)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 8 G _ _ v B L) as D;rewrite task_sub,map_assign,ArithmeticLocalAssignments.assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ D O) S0) A).
Defined.
Definition child G P tag d e j k a E F t y q (M:derives G (funded P)) (I:derives G (prior P d))
 (J:derives G (Le (Succ e) d)) (O:derives G (old P (op tag) [a;E;t;q;e])) (S0:derives G (rawf P Shift [k;t;y]))
 (A:derives G (aligned P j k a E F q e)):derives G (new P (op tag) [a;F;y;q;e]).
Proof.
 pose proof (ArithmeticPrefixRules.use_row G _ d e I J) as L;rewrite instance in L.
 destruct tag;eapply run_layer;[exact M|exact (and_left _ _ _ L)|exact O|exact S0|exact A|
 exact M|exact (and_right _ _ _ L)|exact O|exact S0|exact A].
Defined.

