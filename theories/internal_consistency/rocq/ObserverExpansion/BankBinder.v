(** A single bank serves every occurrence of the operand beneath any number of binders.
    The old observation keeps its original witness and table throughout retraction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments
 ArithmeticBoundedQuantifierBlocks ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticCallBounds ArithmeticFactTransport.
From PTSrk.FiniteObservations Require Import ObservationProgram LookupSpine.
From ObserverSubstitution Require Import VariableWitness ShiftResources ShiftLookup.
From ObserverSubstitution Require PullShift.
From ObserverExpansion Require BankSyntax Membership.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Local Abbreviation cell:=(binary GExtend).
Definition demand P k a E F u q d:=Imp (old P Tree [a;E;u;q;d])
 (Imp (new P Scope [q]) (guarded P F k q)).
Definition selected P k a E F u:=ArithmeticBoundedQuantifierBlocks.alls 2 (old_bound P)
 (demand (map_terms (up 2) P) (up 2 k) (up 2 a) (up 2 E) (up 2 F) (up 2 u) (Var 1) (Var 0)).
Lemma demand_ren P k a E F u q d f:rename_formula f (demand P k a E F u q d)=
 demand (map_terms (rn f) P) (rn f k) (rn f a) (rn f E) (rn f F) (rn f u) (rn f q) (rn f d).
Proof. unfold demand,guarded,old,new;cbn [rename_formula];rewrite !fact_rename,ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma demand_sub P k a E F u q d s:subst_formula s (demand P k a E F u q d)=
 demand (map_terms (subst_term s) P) (subst_term s k) (subst_term s a) (subst_term s E) (subst_term s F) (subst_term s u) (subst_term s q) (subst_term s d).
Proof. unfold demand,guarded,old,new;cbn [subst_formula];rewrite !fact_subst,ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma selected_ren P k a E F u f:rename_formula f (selected P k a E F u)=
 selected (map_terms (rn f) P) (rn f k) (rn f a) (rn f E) (rn f F) (rn f u).
Proof. unfold selected;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,demand_ren,map_up_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma selected_sub P k a E F u s:subst_formula s (selected P k a E F u)=
 selected (map_terms (subst_term s) P) (subst_term s k) (subst_term s a) (subst_term s E) (subst_term s F) (subst_term s u).
Proof. unfold selected;rewrite ArithmeticUniversalBlocks.block_subst,demand_sub,map_up_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma selected_bounded P k a E F u:bounded (selected P k a E F u).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded;repeat first [apply bounded_imp|apply fact_bounded|constructor]. Qed.
Definition use_selected G P k a E F u q d (S0:derives G (selected P k a E F u))
 (H:derives G (old P Tree [a;E;u;q;d])) (Q:derives G (new P Scope [q])):
 derives G (guarded P F k q).
Proof. pose (v:=fun i=>nth i [d;q] Zero).
 assert (B:forall i,i<2->derives G (Le (v i) (old_bound P))) by
 (intros [|[|i]] h;first [exact (old_field _ _ _ _ 4 H)|exact (old_field _ _ _ _ 3 H)|lia]).
 pose proof (ArithmeticUniversalBlocks.assigned 2 G _ _ v B S0) as K;rewrite demand_sub,map_assign,!ArithmeticLocalAssignments.assign_up in K.
 exact (imp_elim _ _ _ (imp_elim _ _ _ K H) Q).
Qed.
Definition establish G P k a E F u (go:forall J f q d,extension G J f->
 derives J (old (map_terms (rn f) P) Tree [rn f a;rn f E;rn f u;q;d])->
 derives J (new (map_terms (rn f) P) Scope [q])->
 derives J (guarded (map_terms (rn f) P) (rn f F) (rn f k) q)):derives G (selected P k a E F u).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro;eapply (go _ _ (Var 1) (Var 0));
 [intros Z h;apply under,under,ArithmeticBoundedQuantifierBlocks.push,h|apply under,here|apply here]. Qed.

Definition parameters P B a E u i:=nth i [B;new_bound P;new_table P;a;E;u;raw_table P;Succ (raw_bound P)] Zero.
Theorem initial G P B a E u xs (M:derives G (models P)) (V:derives G (Le (old_bound P) B))
 (C:derives G (BankSyntax.cover (parameters P B a E u) (Succ B) xs)):
 derives G (selected P Zero a E (cell E xs) u).
Proof.
 apply establish;intros J f q d mv O Q;rewrite ArithmeticBinaryConstructors.binary_rename.
 pose proof (mv _ M) as m;rewrite models_ren in m.
 pose proof (mv _ C) as c;rewrite BankSyntax.cover_ren in c.
 pose (cap:=mv _ V). pose (z:=BankSyntax.act f (parameters P B a E u)).
 assert (qfit:derives J (Le (Succ q) (Succ (rn f B)))) by
   (apply ArithmeticSuccessorDeductions.successor_monotone;eapply transitive;[exact (old_field _ _ _ _ 3 O)|exact cap]).
 pose (entry:=BankSyntax.get _ z _ _ _ c qfit).
 apply imp_intro;eapply LookupSpine.push_newest;[apply under;component m|apply under|apply here].
 eapply imp_elim;[exact (imp_elim _ _ _ entry Q)|].
 eapply (Membership.offer _ z q d);[eapply transitive;[exact (old_field _ _ _ _ 4 O)|exact cap]|
 exact (ShiftResources.copy _ _ _ _ m O)].
Qed.
Theorem under_binder G P k a E F u w xs (M:derives G (models P))
 (S0:derives G (selected P k a E F u)) (shift:derives G (rawf P Shift [Zero;u;w])):
 derives G (selected P (Succ k) a (cell E xs) (cell F xs) w).
Proof.
 apply establish;intros J f q d mv O Q;rewrite ArithmeticBinaryConstructors.binary_rename in O |- *.
 pose proof (mv _ M) as m;rewrite models_ren in m. pose proof (mv _ S0) as s;rewrite selected_ren in s.
 pose proof (mv _ shift) as raw;unfold rawf in raw;rewrite fact_rename in raw.
 pose (retracted:=PullShift.same_table J true _ _ _ _ _ _ _ _ _ _ _ ltac:(component m) ltac:(component m) raw O).
 pose (entry:=use_selected _ _ _ _ _ _ _ _ _ s retracted Q).
 apply imp_intro;eapply LookupSpine.push_old;[apply under;component m| |apply here].
 eapply imp_elim;[apply under;exact entry|eapply transitive;[apply LookupSpine.tail_bound|apply here]].
Qed.
Print Assumptions initial.
Print Assumptions under_binder.
