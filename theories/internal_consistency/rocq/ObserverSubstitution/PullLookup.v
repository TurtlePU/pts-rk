(** Lookup in the extended environment at a bumped index implies lookup at
    the original index. Both sides may have an arbitrary common binder prefix. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticIndexBump ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks
 ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticCallSyntax ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticNormalHistoryTraversal ArithmeticFactTransport.
From PTSrk.FiniteObservations Require Import ObservationProgram ObservationCases LookupSpine.
From ObserverSubstitution Require Import VariableWitness ShiftResources ShiftLookup ShiftInduction PullResources.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Local Abbreviation cell:=(binary GExtend).
Definition line P k E F i q:=
 And (Imp (Le (Succ i) k) (Imp (old P Lookup [E;i;q]) (guarded P F i q)))
     (Imp (Le k i) (Imp (old P Lookup [E;Succ i;q]) (guarded P F i q))).
Definition policy P k E F:=ArithmeticBoundedQuantifierBlocks.alls 2 (old_bound P)
 (line (map_terms (up 2) P) (up 2 k) (up 2 E) (up 2 F) (Var 1) (Var 0)).
Lemma line_ren P k E F i q f:rename_formula f (line P k E F i q)=
 line (map_terms (rn f) P) (rn f k) (rn f E) (rn f F) (rn f i) (rn f q).
Proof. unfold line,old,guarded,new;cbn [rename_formula];rewrite !fact_rename,!ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma line_sub P k E F i q f:subst_formula f (line P k E F i q)=
 line (map_terms (subst_term f) P) (subst_term f k) (subst_term f E) (subst_term f F) (subst_term f i) (subst_term f q).
Proof. unfold line,old,guarded,new;cbn [subst_formula];rewrite !fact_subst,!ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma policy_ren P k E F f:rename_formula f (policy P k E F)=policy (map_terms (rn f) P) (rn f k) (rn f E) (rn f F).
Proof. unfold policy;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,line_ren,map_up_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma policy_sub P k E F f:subst_formula f (policy P k E F)=policy (map_terms (subst_term f) P) (subst_term f k) (subst_term f E) (subst_term f F).
Proof. unfold policy;rewrite ArithmeticUniversalBlocks.block_subst,line_sub,map_up_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma policy_bounded P k E F:bounded (policy P k E F).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_and;apply bounded_imp;
 [constructor|apply bounded_imp|constructor|apply bounded_imp];try apply fact_bounded;
 apply bounded_imp;[constructor|apply fact_bounded|constructor|apply fact_bounded]. Qed.
Lemma read G P k E F i q (A:derives G (policy P k E F))
 (I:derives G (Le i (old_bound P))) (Q:derives G (Le q (old_bound P))):derives G (line P k E F i q).
Proof. pose (v:=fun n=>nth n [q;i] Zero).
 assert (b:forall n,n<2->derives G (Le (v n) (old_bound P))) by (intros [|[|n]] h;first [exact Q|exact I|lia]).
 pose proof (ArithmeticUniversalBlocks.assigned 2 G _ _ v b A) as h;rewrite line_sub,map_assign,!ArithmeticLocalAssignments.assign_up in h;exact h. Qed.
Lemma make G P k E F (go:forall J f i q, extension G J f->derives J (line (map_terms (rn f) P) (rn f k) (rn f E) (rn f F) i q)):
 derives G (policy P k E F).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce;apply go;intros A H;apply ArithmeticBoundedQuantifierBlocks.push,H. Qed.
Lemma base G P E xs (M:derives G (ready P)):derives G (policy P Zero (cell E xs) E).
Proof. apply make;intros J f i q mv;rewrite ArithmeticBinaryConstructors.binary_rename.
 pose proof (mv _ M) as m;rewrite ready_ren in m. apply and_intro.
 - apply imp_intro,false_elim;eapply imp_elim;[apply successor_impossible|eapply transitive;[apply here|apply zero]].
 - do 3 apply imp_intro;eapply copy;[do 3 apply under;exact m|].
   eapply LookupSpine.pop_old;[do 3 apply under;component m|apply under,here].
Qed.
Lemma newest G P k E F xs q (M:derives G (ready P)):derives G (line P (Succ k) (cell E xs) (cell F xs) Zero q).
Proof. apply and_intro.
 - do 3 apply imp_intro;eapply LookupSpine.push_newest;[do 3 apply under;component M| |apply here].
   eapply copy;[do 3 apply under;exact M|eapply ObservationCases.newest;[do 3 apply under;component M|apply under,here]].
 - apply imp_intro,false_elim;eapply imp_elim;[apply successor_impossible|eapply transitive;[apply here|apply zero]].
Qed.
Lemma successor_line G P k E F xs i q (M:derives G (ready P)) (A:derives G (policy P k E F)):
 derives G (line P (Succ k) (cell E xs) (cell F xs) (Succ i) q).
Proof. apply and_intro;do 3 apply imp_intro.
 all:match goal with |-derives (?pay::?look::?cmp::?J) _=>
   pose (m:=under _ pay _ (under _ look _ (under _ cmp _ M)));
   pose (p:=under _ pay _ (under _ look _ (under _ cmp _ A)));
   pose proof (LookupSpine.pop_old _ _ _ _ _ _ _ _ _ ltac:(component m) (under _ pay _ (here _ look))) as child end.
 all:eapply LookupSpine.push_old;[component m| |apply here].
 all:assert (i0:derives _ (Le i (old_bound P))) by
    (first[exact (old_field _ _ _ _ 1 child)|eapply ArithmeticCallBounds.forget_successor;exact (old_field _ _ _ _ 1 child)]).
 all:pose proof (read _ _ _ _ _ _ _ p i0 (old_field _ _ _ _ 2 child)) as pair.
 all:first [pose (branch:=and_left _ _ _ pair); exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ branch ltac:(apply reflects,under,under,here)) child) ltac:(eapply transitive;[apply LookupSpine.tail_bound|apply here]))|
   pose (branch:=and_right _ _ _ pair); exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ branch ltac:(apply reflects,under,under,here)) child) ltac:(eapply transitive;[apply LookupSpine.tail_bound|apply here]))].
Qed.
Lemma line_equal G P k E F i j q (eq:derives G (Eq i j)) (h:derives G (line P k E F i q)):derives G (line P k E F j q).
Proof. pose proof (eq_subst G i j (line (map_terms shift_term P) (shift_term k) (shift_term E) (shift_term F) (Var 0) (shift_term q))) as he;
 unfold inst in he;rewrite !line_sub,!map_sh,!instantiate_shift_term in he;exact (he eq h). Qed.
Theorem extend G P k E F xs (M:derives G (ready P)) (A:derives G (policy P k E F)):
 derives G (policy P (Succ k) (cell E xs) (cell F xs)).
Proof. apply make;intros J f i q mv;rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose proof (mv _ M) as m;rewrite ready_ren in m. pose proof (mv _ A) as a;rewrite policy_ren in a.
 eapply or_elim;[apply (ArithmeticNormalHistoryTraversal.split J i)| |].
 - eapply line_equal;[apply symmetry,here|apply newest,under,m].
 - eapply ex_elim;[apply here|];unfold shift_formula;rewrite line_ren,!ArithmeticBinaryConstructors.binary_rename.
   eapply line_equal;[apply symmetry;eapply and_right,here|].
   eapply successor_line.
   + pose proof (renaming _ _ S m) as m';rewrite ready_ren in m';apply under,under,m'.
   + pose proof (renaming _ _ S a) as a';rewrite policy_ren in a';apply under,under,a'.
Qed.
Print Assumptions extend.

