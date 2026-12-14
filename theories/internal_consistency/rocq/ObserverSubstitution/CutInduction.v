(** Joint bounded predicate for forward substitution. The stored witness has a checked exponent budget indexed by the original proof. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticStrongInduction ArithmeticGroundHornSyntax
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticFormulaActions.
From ObserverSubstitution Require Import VariableWitness ShiftResources ShiftLookup.
From ObserverSubstitution Require Import PullResources PullLookup ForwardBank.
From PTSrk.SelfConsistency Require Import ArithmeticDiscreteOrder ArithmeticStructuralCallBounds ArithmeticCallBounds ArithmeticCallEnvelope ArithmeticPairEnvelope ArithmeticDigitSubstitution ArithmeticPairDeductions ArithmeticBinaryConstructors ArithmeticTreeCodes ArithmeticCallSyntax.
Import ArithmeticTreeCodes.ArithmeticTreeCodes ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.

Local Abbreviation cell:=(binary GExtend).
Definition rebuilt P (tree:bool) a F b q d:= BEx (new_bound P)
 (And (fits (map_terms sh P) (sh d) (Var 0)) (new (map_terms sh P) (if tree then Tree else Children) [sh a;sh F;sh b;sh q;Var 0])).
Lemma rebuilt_ren P tag a F b q d f:rename_formula f (rebuilt P tag a F b q d)=
 rebuilt (map_terms (rn f) P) tag (rn f a) (rn f F) (rn f b) (rn f q) (rn f d).
Proof. unfold rebuilt,BEx,new;cbn [rename_formula];rewrite fits_ren,fact_rename;cbn [map rename_term map_terms ShiftResources.new_table ShiftResources.new_bound];rewrite !ArithmeticFormulaActions.rename_shift;unfold fits;cbn [map_terms pool];rewrite ?ArithmeticFormulaActions.rename_shift,?ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma rebuilt_sub P tag a F b q d f:subst_formula f (rebuilt P tag a F b q d)=
 rebuilt (map_terms (subst_term f) P) tag (subst_term f a) (subst_term f F) (subst_term f b) (subst_term f q) (subst_term f d).
Proof. unfold rebuilt,BEx,new;cbn [subst_formula];rewrite fits_sub,fact_subst;cbn [map subst_term map_terms ShiftResources.new_table ShiftResources.new_bound];rewrite !ArithmeticDigitSubstitution.lift_shift;unfold fits;cbn [map_terms pool];rewrite ?ArithmeticFormulaActions.rename_shift,?ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Definition save G P (tag:bool) a F b q d e (fit:derives G (fits P d e))
 (row:derives G (new P (if tag then Tree else Children) [a;F;b;q;e])):derives G (rebuilt P tag a F b q d).
Proof. apply (ex_intro _ _ e);unfold inst,new;cbn [subst_formula];rewrite fits_sub,fact_subst;cbn [map subst_term replace_zero map_terms ShiftResources.new_bound ShiftResources.new_table];rewrite !instantiate_shift_term.
 apply and_intro;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ _ 4 row)|apply and_intro;[unfold fits;cbn [map_terms pool];rewrite instantiate_shift_term;exact fit|exact row]]. Qed.
Definition use_rebuilt G P tag a F b q d Z (h:derives G (rebuilt P tag a F b q d))
 (go:forall J f e,extension G J f->derives J (fits (map_terms (rn f) P) (rn f d) e)->
 derives J (new (map_terms (rn f) P) (if tag then Tree else Children) [rn f a;rn f F;rn f b;rn f q;e])->derives J (rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact h|];apply (go _ S (Var 0));[intros x p;apply under;exact (renaming _ _ S p)|eapply and_left,and_right,here|eapply and_right,and_right,here]. Qed.
Definition aligned P k a E F u:=And (Le F E) (And (policy P k E F) (selected P k a E F u)).
Definition op (tree:bool):=if tree then Tree else Children.
Definition task P tree d k a E F u b y q:=Imp (old P (op tree) [a;E;b;q;d])
 (Imp (rawf P Substitute [k;u;b;y]) (Imp (aligned P k a E F u) (rebuilt P tree a F y q d))).
Definition layer P tree d:=ArithmeticBoundedQuantifierBlocks.alls 8 (new_bound P)
 (task (map_terms (up 8) P) tree (up 8 d) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition both P d:=And (layer P true d) (layer P false d).
Definition property P:=both (map_terms sh P) (Var 0).
Definition prior P d:=ArithmeticInductionSyntax.before (property P) d.
Lemma aligned_ren P k a E F u f:rename_formula f (aligned P k a E F u)=aligned (map_terms (rn f) P) (rn f k) (rn f a) (rn f E) (rn f F) (rn f u).
Proof. unfold aligned;cbn [rename_formula];rewrite policy_ren,selected_ren;reflexivity. Qed.
Lemma aligned_sub P k a E F u f:subst_formula f (aligned P k a E F u)=aligned (map_terms (subst_term f) P) (subst_term f k) (subst_term f a) (subst_term f E) (subst_term f F) (subst_term f u).
Proof. unfold aligned;cbn [subst_formula];rewrite policy_sub,selected_sub;reflexivity. Qed.
Lemma task_ren P tag d k a E F u b y q f:rename_formula f (task P tag d k a E F u b y q)=task (map_terms (rn f) P) tag (rn f d) (rn f k) (rn f a) (rn f E) (rn f F) (rn f u) (rn f b) (rn f y) (rn f q).
Proof. unfold task,old,new,rawf;cbn [rename_formula];rewrite !fact_rename,aligned_ren,rebuilt_ren;reflexivity. Qed.
Lemma task_sub P tag d k a E F u b y q f:subst_formula f (task P tag d k a E F u b y q)=task (map_terms (subst_term f) P) tag (subst_term f d) (subst_term f k) (subst_term f a) (subst_term f E) (subst_term f F) (subst_term f u) (subst_term f b) (subst_term f y) (subst_term f q).
Proof. unfold task,old,new,rawf;cbn [subst_formula];rewrite !fact_subst,aligned_sub,rebuilt_sub;reflexivity. Qed.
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
Proof. apply bounded_and;apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold task,aligned,rebuilt;repeat first [apply selected_bounded|apply policy_bounded|apply fact_bounded|apply bounded_le|apply bounded_imp|apply bounded_and|apply bounded_ex]. Qed.

Definition after_binder G P k a E F u w xs b q d (M:derives G (ready P)) (A:derives G (aligned P k a E F u))
 (body:derives G (old P Tree [a;cell E xs;b;q;d])) (S0:derives G (rawf P Shift [Zero;u;w])):
 derives G (aligned P (Succ k) a (cell E xs) (cell F xs) w).
Proof. pose (m:=and_left _ _ _ M). pose (small:=and_left _ _ _ A).
 assert (env:derives G (Le (cell F xs) (cell E xs))) by
 (unfold binary,unary;repeat apply ArithmeticStructuralCallBounds.pair_monotone;auto using reflexive).
 apply and_intro;[exact env|apply and_intro;[eapply PullLookup.extend;[exact (PullResources.from_models _ _ m)|exact (and_left _ _ _ (and_right _ _ _ A))]|]].
 eapply ForwardBank.under_binder;[exact M|exact (and_right _ _ _ (and_right _ _ _ A))|exact S0| |].
 - eapply transitive;[exact (old_field _ _ _ _ 0 body)|component m].
 - eapply transitive;[exact env|eapply transitive;[exact (old_field _ _ _ _ 1 body)|component m]].
Qed.
Definition run_layer G P tag d k a E F u b y q (M:derives G (models P)) (L:derives G (layer P tag d))
 (O:derives G (old P (op tag) [a;E;b;q;d])) (S0:derives G (rawf P Substitute [k;u;b;y]))
 (A:derives G (aligned P k a E F u)) :derives G (rebuilt P tag a F y q d).
Proof.
 pose (v:=fun i=>nth i [q;y;b;u;F;E;a;k] Zero).
 assert (B:forall i,i<8->derives G (Le (v i) (new_bound P))).
 { intros [|[|[|[|[|[|[|[|i]]]]]]]] I;try lia;cbn [v nth];apply (within G P _ M).
   all:first [apply field;eapply transitive;[exact (and_left _ _ _ A)|eapply transitive;[exact (old_field _ _ _ _ 1 O)|component M]]|
     apply field;eapply transitive;[first [exact (old_field _ _ _ _ 3 O)|exact (raw_field _ _ _ _ 2 S0)|exact (raw_field _ _ _ _ 1 S0)|exact (raw_field _ _ _ _ 3 S0)|
       exact (old_field _ _ _ _ 2 O)|exact (old_field _ _ _ _ 1 O)|exact (old_field _ _ _ _ 0 O)|exact (raw_field _ _ _ _ 0 S0)]|component M]]. }
 pose proof (ArithmeticUniversalBlocks.assigned 8 G _ _ v B L) as D;rewrite task_sub,map_assign,ArithmeticLocalAssignments.assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ D O) S0) A).
Defined.
Definition child G P tag d e k a E F u b y q (M:derives G (models P)) (I:derives G (prior P d))
 (J:derives G (Le (Succ e) d)) (O:derives G (old P (op tag) [a;E;b;q;e])) (S0:derives G (rawf P Substitute [k;u;b;y]))
 (A:derives G (aligned P k a E F u)) :derives G (rebuilt P tag a F y q e).
Proof.
 pose proof (ArithmeticPrefixRules.use_row G _ d e I J) as L;rewrite instance in L.
 destruct tag;eapply run_layer;[exact M|exact (and_left _ _ _ L)|exact O|exact S0|exact A|
 exact M|exact (and_right _ _ _ L)|exact O|exact S0|exact A].
Defined.

