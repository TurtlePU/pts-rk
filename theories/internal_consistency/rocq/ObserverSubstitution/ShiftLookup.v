(** A bounded lookup policy for shifting an open operand. It is established
    at insertion of a fresh cell and preserved when both sides bind a cell. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticCallSyntax
 ArithmeticFactTransport ArithmeticIndexBump ArithmeticUniversalBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticClauseAssignments
 ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticBinaryConstructors ArithmeticArgumentPruning.
From PTSrk.FiniteObservations Require Import ObservationProgram ObservationCases LookupSpine.
From ObserverSubstitution Require Import VariableWitness ShiftResources.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Local Abbreviation rn:=rename_term.
Local Abbreviation cell:=(binary GExtend).
Definition guarded P F i q:=Imp (Le (invoke Lookup [F;i;q]) (new_bound P)) (new P Lookup [F;i;q]).
Definition line P k F i q:=And (Imp (Le (Succ i) k) (guarded P F i q))
                               (Imp (Le k i) (guarded P F (Succ i) q)).
Definition point P k E F i q:=Imp (old P Lookup [E;i;q]) (line P k F i q).
Definition policy P k E F:=ArithmeticBoundedQuantifierBlocks.alls 2 (old_bound P)
 (point (map_terms (up 2) P) (up 2 k) (up 2 E) (up 2 F) (Var 1) (Var 0)).
Lemma map_up_ren P n f:map_terms (rn (ArithmeticClauseRenaming.lift_many n f)) (map_terms (up n) P)=map_terms (up n) (map_terms (rn f) P).
Proof. destruct P;unfold map_terms;cbn [ShiftResources.raw_bound ShiftResources.raw_table ShiftResources.old_bound ShiftResources.old_table ShiftResources.new_bound ShiftResources.new_table ShiftResources.pool];now rewrite !ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma map_up_sub P n f:map_terms (subst_term (ArithmeticGroundHornSyntax.lifts n f)) (map_terms (up n) P)=map_terms (up n) (map_terms (subst_term f) P).
Proof. destruct P;unfold map_terms;cbn [ShiftResources.raw_bound ShiftResources.raw_table ShiftResources.old_bound ShiftResources.old_table ShiftResources.new_bound ShiftResources.new_table ShiftResources.pool];now rewrite !ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma map_assign P n a:map_terms (subst_term (ArithmeticLocalAssignments.assign n a)) (map_terms (up n) P)=P.
Proof. destruct P;unfold map_terms;cbn [ShiftResources.raw_bound ShiftResources.raw_table ShiftResources.old_bound ShiftResources.old_table ShiftResources.new_bound ShiftResources.new_table ShiftResources.pool];now rewrite !ArithmeticLocalAssignments.assign_up. Qed.
Lemma line_ren P k F i q f:rename_formula f (line P k F i q)=line (map_terms (rn f) P) (rn f k) (rn f F) (rn f i) (rn f q).
Proof. unfold line,guarded,new;cbn [rename_formula];rewrite !fact_rename,!ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma line_sub P k F i q f:subst_formula f (line P k F i q)=line (map_terms (subst_term f) P) (subst_term f k) (subst_term f F) (subst_term f i) (subst_term f q).
Proof. unfold line,guarded,new;cbn [subst_formula];rewrite !fact_subst,!ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma point_ren P k E F i q f:rename_formula f (point P k E F i q)=point (map_terms (rn f) P) (rn f k) (rn f E) (rn f F) (rn f i) (rn f q).
Proof. unfold point,old;cbn [rename_formula];rewrite fact_rename,line_ren;reflexivity. Qed.
Lemma point_sub P k E F i q f:subst_formula f (point P k E F i q)=point (map_terms (subst_term f) P) (subst_term f k) (subst_term f E) (subst_term f F) (subst_term f i) (subst_term f q).
Proof. unfold point,old;cbn [subst_formula];rewrite fact_subst,line_sub;reflexivity. Qed.
Lemma policy_ren P k E F f:rename_formula f (policy P k E F)=policy (map_terms (rn f) P) (rn f k) (rn f E) (rn f F).
Proof. unfold policy;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,map_up_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma policy_sub P k E F f:subst_formula f (policy P k E F)=policy (map_terms (subst_term f) P) (subst_term f k) (subst_term f E) (subst_term f F).
Proof. unfold policy;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,map_up_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma policy_bounded P k E F:bounded (policy P k E F).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[apply fact_bounded|].
 apply bounded_and;apply bounded_imp;[constructor|apply bounded_imp;[constructor|apply fact_bounded]|constructor|apply bounded_imp;[constructor|apply fact_bounded]]. Qed.
Definition read G P k E F i q (K:derives G (policy P k E F)) (O:derives G (old P Lookup [E;i;q])) :
 derives G (line P k F i q).
Proof.
 pose (a:=fun z=>nth z [q;i] Zero).
 assert (L:forall z,z<2->derives G (Le (a z) (old_bound P))) by
 (intros [|[|z]] H;try lia;first [exact (old_field _ _ _ _ 1 O)|exact (old_field _ _ _ _ 2 O)]).
 pose proof (ArithmeticUniversalBlocks.assigned 2 G _ _ a L K) as H;rewrite point_sub,map_assign,!ArithmeticLocalAssignments.assign_up in H.
 exact (imp_elim _ _ _ H O).
Defined.
Definition make G P k E F (go:forall J f i q,extension G J f->derives J (old (map_terms (rn f) P) Lookup [rn f E;i;q])->
 derives J (line (map_terms (rn f) P) (rn f k) (rn f F) i q)):derives G (policy P k E F).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply (go _ _ (Var 1) (Var 0));[apply enter|apply here]. Defined.
Definition base G P E xs (M:derives G (models P)):derives G (policy P Zero E (cell E xs)).
Proof. apply make;intros J f i q mv look;rewrite ArithmeticBinaryConstructors.binary_rename.
 pose proof (mv _ M) as m;rewrite models_ren in m.
 apply and_intro;apply imp_intro.
 - apply false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
   eapply transitive;[apply here|apply zero].
 - apply imp_intro;eapply LookupSpine.push_old;[do 2 apply under;component m|do 2 apply under;exact (copy _ _ _ _ m look)|apply here].
Defined.
Definition line_index G P k E i j q (E0:derives G (Eq i j)) (L:derives G (line P k E i q)):derives G (line P k E j q).
Proof.
 pose proof (eq_subst G i j (line (map_terms shift_term P) (shift_term k) (shift_term E) (Var 0) (shift_term q))) as H.
 unfold inst in H;rewrite !line_sub,!instantiate_shift_term in H.
 assert (fixP:forall t,map_terms (subst_term (replace_zero t)) (map_terms shift_term P)=P).
 { intro t;destruct P;unfold map_terms;cbn [ShiftResources.raw_bound ShiftResources.raw_table ShiftResources.old_bound ShiftResources.old_table ShiftResources.new_bound ShiftResources.new_table ShiftResources.pool];now rewrite !instantiate_shift_term. }
 rewrite !fixP in H;exact (H E0 L).
Defined.

Definition first_line G P k F xs q (M:derives G (models P)) (H:derives G (old P Maximum [xs;q])):
 derives G (line P (Succ k) (cell F xs) Zero q).
Proof.
 apply and_intro;apply imp_intro.
 - apply imp_intro;eapply LookupSpine.push_newest;[do 2 apply under;component M|do 2 apply under;exact (copy _ _ _ _ M H)|apply here].
 - apply false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|];eapply transitive;[apply here|apply zero].
Defined.
Definition next_line G P k F xs i q (M:derives G (models P)) (H:derives G (line P k F i q)):
 derives G (line P (Succ k) (cell F xs) (Succ i) q).
Proof.
 apply and_intro;apply imp_intro,imp_intro;eapply LookupSpine.push_old;
 [do 2 apply under;component M| |apply here|do 2 apply under;component M| |apply here].
 all:eapply imp_elim;[eapply imp_elim;[do 2 apply under;first [exact (and_left _ _ _ H)|exact (and_right _ _ _ H)]|
     apply ArithmeticDiscreteOrder.reflects,under,here]|eapply transitive;[apply LookupSpine.tail_bound|apply here]].
Defined.

Theorem extend G P k E F xs (M:derives G (models P)) (K:derives G (policy P k E F)) :
 derives G (policy P (Succ k) (cell E xs) (cell F xs)).
Proof.
 apply make;intros J f i q mv look;rewrite ArithmeticBinaryConstructors.binary_rename in look |- *.
 pose (P':=map_terms (rn f) P);pose (e:=rn f E);pose (u:=rn f xs).
 pose proof (mv _ M) as m;rewrite models_ren in m.
 pose proof (mv _ K) as pol;rewrite policy_ren in pol.
 eapply (cases_for _ _ lookup_group);[component m|exact look|].
 cbn [branches];split;[|split;[|exact tt]];unfold branch,ArithmeticQuantifierBlocks.raise;rewrite line_ren,ArithmeticBinaryConstructors.binary_rename.
 all:match goal with |- derives (?mat::ArithmeticBoundedQuantifierBlocks.context ?n ?v ?g) _ =>
   pose (lift:=enter g n v mat);pose (fr:=fun z=>n+z);
   pose proof (lift _ m) as m';rewrite models_ren in m';
   pose proof (lift _ pol) as K';rewrite policy_ren in K';
   lazymatch mat with ArithmeticRelativeHornActions.matrix ?r ?R ?d ?H ?j ?h =>
    let ts:=lazymatch r with lookup_first=>constr:([Var 0;Var 2])|lookup_next=>constr:([Var 1;Var 2;Var 3]) end in
    let op:=lazymatch r with lookup_first=>constr:(Maximum)|lookup_next=>constr:(Lookup) end in
    pose proof (recursive_premise _ r R d H j h 0 op ts ltac:(cbn;lia) eq_refl (here (ArithmeticBoundedQuantifierBlocks.context n v g) mat)) as child end end.
 - apply (line_index _ _ _ _ Zero);[read_field 1|]. apply first_line;[exact m'|].
   eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 2]);[|exact child].
   split;[eapply ArithmeticBinaryConstructors.binary_second;read_field 0|split;[read_field 2|exact tt]].
 - eapply (line_index _ _ _ _ (Succ (Var 2)));[read_field 1|]. apply next_line;[exact m'|].
   eapply read;[exact K'|].
   eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 1;Var 2;Var 3]);[|exact child].
   split;[eapply ArithmeticBinaryConstructors.binary_first;read_field 0|split;[apply eq_reflexivity|split;[read_field 2|exact tt]]].
Qed.
Print Assumptions base.
Print Assumptions extend.
