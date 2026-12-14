(** Every lookup of the selected body variable supplies a pool-bounded
    witness of the current operand in the receiving table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments
 ArithmeticBoundedQuantifierBlocks ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticEquality
 ArithmeticBinaryConstructors ArithmeticDigitSubstitution ArithmeticCallBounds ArithmeticFactTransport.
From PTSrk.FiniteObservations Require Import ObservationProgram LookupSpine ObservationCases ArgumentSelection.
From ObserverSubstitution Require Import VariableWitness ShiftResources ShiftLookup ShiftInduction.
From ObserverSubstitution Require ForwardShift ForwardBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation cell:=(binary GExtend).
Definition ready P:=And (models P) (Le (ceiling (ForwardBudget.scale P)) (new_bound P)).
Lemma ready_ren P f:rename_formula f (ready P)=ready (map_terms (rn f) P).
Proof. unfold ready;cbn [rename_formula];rewrite models_ren;reflexivity. Qed.
Definition supplied P a F u q:=BEx (pool P) (new (map_terms sh P) Tree [sh a;sh F;sh u;sh q;Var 0]).
Lemma supplied_ren P a F u q f:rename_formula f (supplied P a F u q)=supplied (map_terms (rn f) P) (rn f a) (rn f F) (rn f u) (rn f q).
Proof. unfold supplied,BEx,new;cbn [rename_formula];rewrite fact_rename;cbn [map rename_term map_terms ShiftResources.new_bound ShiftResources.new_table];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma supplied_sub P a F u q f:subst_formula f (supplied P a F u q)=supplied (map_terms (subst_term f) P) (subst_term f a) (subst_term f F) (subst_term f u) (subst_term f q).
Proof. unfold supplied,BEx,new;cbn [subst_formula];rewrite fact_subst;cbn [map subst_term map_terms ShiftResources.new_bound ShiftResources.new_table];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma offer G P a F u q d (L:derives G (Le d (pool P))) (O:derives G (new P Tree [a;F;u;q;d])):derives G (supplied P a F u q).
Proof. apply (ex_intro _ _ d);unfold inst,new;cbn [subst_formula];rewrite fact_subst;cbn [map subst_term replace_zero map_terms ShiftResources.new_bound ShiftResources.new_table];rewrite !instantiate_shift_term;apply and_intro;assumption. Qed.
Lemma use_supply G P a F u q Z (H:derives G (supplied P a F u q))
 (go:forall J f d,extension G J f->derives J (Le d (rn f (pool P)))->derives J (new (map_terms (rn f) P) Tree [rn f a;rn f F;rn f u;rn f q;d])->derives J (rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact H|];apply (go _ S (Var 0));[intros x p;apply under;exact (renaming _ _ S p)|eapply and_left,here|eapply and_right,here]. Qed.
Definition demand P k a E F u q:=Imp (old P Lookup [E;k;q]) (supplied P a F u q).
Definition selected P k a E F u:=BAll (old_bound P) (demand (map_terms sh P) (sh k) (sh a) (sh E) (sh F) (sh u) (Var 0)).
Lemma demand_ren P k a E F u q f:rename_formula f (demand P k a E F u q)=demand (map_terms (rn f) P) (rn f k) (rn f a) (rn f E) (rn f F) (rn f u) (rn f q).
Proof. unfold demand,old;cbn [rename_formula];rewrite fact_rename,supplied_ren;reflexivity. Qed.
Lemma demand_sub P k a E F u q f:subst_formula f (demand P k a E F u q)=demand (map_terms (subst_term f) P) (subst_term f k) (subst_term f a) (subst_term f E) (subst_term f F) (subst_term f u) (subst_term f q).
Proof. unfold demand,old;cbn [subst_formula];rewrite fact_subst,supplied_sub;reflexivity. Qed.
Lemma shifted_map P f:map_terms (rn (lift_rename f)) (map_terms sh P)=map_terms sh (map_terms (rn f) P).
Proof. destruct P;unfold map_terms;projections;now rewrite !ArithmeticFormulaActions.rename_shift. Qed.
Lemma substituted_map P f:map_terms (subst_term (lift_subst f)) (map_terms sh P)=map_terms sh (map_terms (subst_term f) P).
Proof. destruct P;unfold map_terms;projections;now rewrite !ArithmeticDigitSubstitution.lift_shift. Qed.

Lemma selected_ren P k a E F u f:rename_formula f (selected P k a E F u)=selected (map_terms (rn f) P) (rn f k) (rn f a) (rn f E) (rn f F) (rn f u).
Proof. unfold selected,BAll;cbn [rename_formula];rewrite demand_ren,shifted_map,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma selected_sub P k a E F u f:subst_formula f (selected P k a E F u)=selected (map_terms (subst_term f) P) (subst_term f k) (subst_term f a) (subst_term f E) (subst_term f F) (subst_term f u).
Proof. unfold selected,BAll;cbn [subst_formula];rewrite demand_sub,substituted_map,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma selected_bounded P k a E F u:bounded (selected P k a E F u).
Proof. apply bounded_all,bounded_imp;[apply fact_bounded|apply bounded_ex,fact_bounded]. Qed.
Lemma read G P k a E F u q (S0:derives G (selected P k a E F u)) (L:derives G (old P Lookup [E;k;q])):derives G (supplied P a F u q).
Proof. pose proof (all_elim _ _ q S0) as h;unfold inst in h;cbn [subst_formula] in h;rewrite demand_sub,map_sh,!instantiate_shift_term in h.
 exact (imp_elim _ _ _ (imp_elim _ _ _ h (old_field _ _ _ _ 2 L)) L). Qed.
Lemma establish G P k a E F u
 (go:forall J f q,extension G J f->derives J (old (map_terms (rn f) P) Lookup [rn f E;rn f k;q])->derives J (supplied (map_terms (rn f) P) (rn f a) (rn f F) (rn f u) q)):
 derives G (selected P k a E F u).
Proof. apply all_intro,imp_intro,imp_intro;apply (go _ S (Var 0));[intros Z h;apply under,under;exact (renaming _ _ S h)|apply here]. Qed.
Ltac push_fact mv H:=let h:=fresh in pose proof (mv _ H) as h;unfold rawf,old,new in h;
 rewrite ?ready_ren,?models_ren,?selected_ren,?fact_rename in h;cbn [map rename_formula rename_term] in h;rewrite ?ArithmeticBinaryConstructors.binary_rename in h;exact h.
Lemma initial G P a F u xs ds (M:derives G (models P)) (bank:derives G (old P Children [a;F;u;xs;ds])):
 derives G (selected P Zero a (cell F xs) F u).
Proof. apply establish;intros J f q mv look;rewrite ArithmeticBinaryConstructors.binary_rename in look.
 pose (P':=map_terms (rn f) P). assert (m:derives J (models P')) by (push_fact mv M).
 assert (b:derives J (old P' Children [rn f a;rn f F;rn f u;rn f xs;rn f ds])) by (push_fact mv bank).
 pose (mem:=ObservationCases.newest _ _ _ _ _ _ _ _ ltac:(component m) look).
 pose (arg:=ArgumentSelection.select_argument _ _ _ _ _ _ _ _ _ _ _ ltac:(component m) mem b).
 assert (small:derives J (Le (old_bound P') (pool P'))) by (component m).
 eapply ex_elim;[exact arg|];unfold shift_formula;rewrite supplied_ren.
 eapply (offer _ _ _ _ _ _ (Var 0));[eapply transitive;[eapply and_left,here|apply under;exact (renaming _ _ S small) ]|].
 apply ShiftResources.copy;[apply under;pose proof (renaming _ _ S m) as z;rewrite models_ren in z;exact z|eapply and_right,here].
Qed.
Lemma under_binder G P k a E F u w xs (M:derives G (ready P))
 (S0:derives G (selected P k a E F u)) (shift:derives G (rawf P Shift [Zero;u;w]))
 (A:derives G (Le a (pool P))) (B:derives G (Le (cell F xs) (pool P))):
 derives G (selected P (Succ k) a (cell E xs) (cell F xs) w).
Proof. apply establish;intros J f q mv look;rewrite !ArithmeticBinaryConstructors.binary_rename in look |- *.
 pose (P':=map_terms (rn f) P). assert (m:derives J (ready P')) by (push_fact mv M).
 pose (md:=and_left _ _ _ m).
 pose (parent:=LookupSpine.pop_old _ _ _ _ _ _ _ _ _ ltac:(component md) look).
 assert (sel:derives J (selected P' (rn f k) (rn f a) (rn f E) (rn f F) (rn f u))) by (push_fact mv S0).
 pose (entry:=read _ _ _ _ _ _ _ _ sel parent).
 assert (qfit:derives J (Le q (pool P'))) by (eapply transitive;[exact (old_field _ _ _ _ 2 parent)|component md]).
 assert (label:derives J (Le (rn f a) (pool P'))) by (push_fact mv A).
 assert (cellfit:derives J (Le (cell (rn f F) (rn f xs)) (pool P'))) by (push_fact mv B).
 assert (lift:derives J (rawf P' Shift [Zero;rn f u;rn f w])) by (push_fact mv shift).
 eapply use_supply;[exact entry|];intros K g d push small row;rewrite supplied_ren,ArithmeticBinaryConstructors.binary_rename.
 assert (m2:derives K (ready (map_terms (rn g) P'))) by (push_fact push m).
 pose (md2:=and_left _ _ _ m2).
 apply (offer K (map_terms (rn g) P') _ _ _ _ d small).
 eapply (ForwardShift.insert_head _ true (raw_bound (map_terms (rn g) P')) (raw_table (map_terms (rn g) P')) _ _ (pool (map_terms (rn g) P')));[component md2|component md2|component md2|exact (and_right _ _ _ m2)|
 push_fact push label|push_fact push cellfit|push_fact push qfit|exact small|exact row|push_fact push lift].
Qed.
Print Assumptions initial.
Print Assumptions under_binder.
