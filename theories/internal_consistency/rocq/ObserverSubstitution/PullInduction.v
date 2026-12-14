(** Joint induction on the incoming observer proof. Here t is the output of the raw Shift and y is its input. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticStrongInduction ArithmeticGroundHornSyntax
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticFormulaActions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticStructuralCallBounds ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticDiscreteOrder.
From ObserverSubstitution Require Import VariableWitness ShiftResources ShiftLookup PullResources PullLookup ShiftOrder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Definition aligned P k E F:=And (Le F E) (policy P k E F).
Definition op (tree:bool):=if tree then Tree else Children.
Definition task P tree d k a E F t y q:=Imp (old P (op tree) [a;E;t;q;d])
 (Imp (rawf P Shift [k;y;t]) (Imp (aligned P k E F) (new P (op tree) [a;F;y;q;d]))).
Definition layer P tree d:=ArithmeticBoundedQuantifierBlocks.alls 7 (Add (raw_bound P) (old_bound P))
 (task (map_terms (up 7) P) tree (up 7 d) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition both P d:=And (layer P true d) (layer P false d).
Definition property P:=both (map_terms sh P) (Var 0).
Definition prior P d:=ArithmeticInductionSyntax.before (property P) d.

Lemma aligned_ren P k E F f:rename_formula f (aligned P k E F)=aligned (map_terms (rn f) P) (rn f k) (rn f E) (rn f F).
Proof. unfold aligned;cbn [rename_formula];rewrite policy_ren;reflexivity. Qed.
Lemma aligned_sub P k E F f:subst_formula f (aligned P k E F)=aligned (map_terms (subst_term f) P) (subst_term f k) (subst_term f E) (subst_term f F).
Proof. unfold aligned;cbn [subst_formula];rewrite policy_sub;reflexivity. Qed.
Lemma task_ren P tag d k a E F t y q f:rename_formula f (task P tag d k a E F t y q)=task (map_terms (rn f) P) tag (rn f d) (rn f k) (rn f a) (rn f E) (rn f F) (rn f t) (rn f y) (rn f q).
Proof. unfold task,old,new,rawf;cbn [rename_formula];rewrite !fact_rename,aligned_ren;reflexivity. Qed.
Lemma task_sub P tag d k a E F t y q f:subst_formula f (task P tag d k a E F t y q)=task (map_terms (subst_term f) P) tag (subst_term f d) (subst_term f k) (subst_term f a) (subst_term f E) (subst_term f F) (subst_term f t) (subst_term f y) (subst_term f q).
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
Proof. apply bounded_and;apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;try apply fact_bounded.
 all:apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply bounded_and;[constructor|apply policy_bounded]|apply fact_bounded]]. Qed.
Definition align_equal G P k E E' F (Y:derives G (Eq E E')) (H:derives G (aligned P k E F)):derives G (aligned P k E' F).
Proof. pose proof (eq_subst G E E' (aligned (map_terms sh P) (sh k) (Var 0) (sh F))) as K;
 unfold inst in K;rewrite !aligned_sub,!map_sh,!instantiate_shift_term in K;exact (K Y H). Defined.
Definition after_binder G P k E F xs (M:derives G (ready P)) (A:derives G (aligned P k E F))
:derives G (aligned P (Succ k) (binary GExtend E xs) (binary GExtend F xs)).
Proof. apply and_intro;[apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;[exact (and_left _ _ _ A)|apply reflexive]]|apply PullLookup.extend;[exact M|exact (and_right _ _ _ A)]]. Defined.

Definition run_layer G P tag d k a E F t y q (M:derives G (ready P)) (L:derives G (layer P tag d))
 (O:derives G (old P (op tag) [a;E;t;q;d])) (S0:derives G (rawf P Shift [k;y;t]))
 (A:derives G (aligned P k E F)):derives G (new P (op tag) [a;F;y;q;d]).
Proof.
 pose (v:=fun i=>nth i [q;y;t;F;E;a;k] Zero).
 assert (B:forall i,i<7->derives G (Le (v i) (Add (raw_bound P) (old_bound P)))).
 { intros [|[|[|[|[|[|[|i]]]]]]] I;try lia;cbn [v nth].
   all:first [eapply transitive;[first [exact (raw_field _ _ _ _ 0 S0)|exact (raw_field _ _ _ _ 1 S0)]|apply ArithmeticAdditionCancellation.extend_right]|
    eapply transitive;[first [exact (old_field _ _ _ _ 0 O)|exact (old_field _ _ _ _ 1 O)|exact (old_field _ _ _ _ 2 O)|exact (old_field _ _ _ _ 3 O)|
      exact (transitive _ _ _ _ (and_left _ _ _ A) (old_field _ _ _ _ 1 O))]|apply ArithmeticDigitBounds.extend_left]]. }
 pose proof (ArithmeticUniversalBlocks.assigned 7 G _ _ v B L) as D;rewrite task_sub,map_assign,ArithmeticLocalAssignments.assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ D O) S0) A).
Defined.
Definition child G P tag d e k a E F t y q (M:derives G (ready P)) (I:derives G (prior P d))
 (J:derives G (Le (Succ e) d)) (O:derives G (old P (op tag) [a;E;t;q;e])) (S0:derives G (rawf P Shift [k;y;t]))
 (A:derives G (aligned P k E F)):derives G (new P (op tag) [a;F;y;q;e]).
Proof.
 pose proof (ArithmeticPrefixRules.use_row G _ d e I J) as L;rewrite instance in L.
 destruct tag;eapply run_layer;[exact M|exact (and_left _ _ _ L)|exact O|exact S0|exact A|
 exact M|exact (and_right _ _ _ L)|exact O|exact S0|exact A].
Defined.

Definition head_price G P tag d k a E F t y q (M:derives G (ready P))
 (O:derives G (old P (op tag) [a;E;t;q;d])) (S0:derives G (rawf P Shift [k;y;t])) (A:derives G (aligned P k E F)):
 derives G (Le (invoke (op tag) [a;F;y;q;d]) (new_bound P)).
Proof.
 assert (sub:derives G (Le y t)) by (eapply ShiftOrder.bound;[component M|exact S0]).
 eapply transitive;[|component M]. eapply transitive;[|apply ArithmeticDiscreteOrder.reflects;exact (and_left _ _ _ O)].
 repeat first [apply reflexive|exact sub|exact (and_left _ _ _ A)|apply ArithmeticStructuralCallBounds.pair_monotone].
Qed.
