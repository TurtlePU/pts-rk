(** Guarded weakening of lookup only uses inclusion of the two observer tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticCallSyntax
 ArithmeticFactTransport ArithmeticIndexBump ArithmeticUniversalBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticClauseAssignments
 ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticBinaryConstructors ArithmeticArgumentPruning.
From PTSrk.FiniteObservations Require Import ObservationProgram ObservationCases LookupSpine.
From ObserverSubstitution Require Import VariableWitness ShiftResources ShiftLookup PullResources.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Local Abbreviation rn:=rename_term.
Local Abbreviation cell:=(binary GExtend).
Definition base G P E xs (M:derives G (ready P)):derives G (policy P Zero E (cell E xs)).
Proof. apply ShiftLookup.make;intros J f i q mv look;rewrite ArithmeticBinaryConstructors.binary_rename.
 pose proof (mv _ M) as m;rewrite ready_ren in m.
 apply and_intro;apply imp_intro.
 - apply false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
   eapply transitive;[apply here|apply zero].
 - apply imp_intro;eapply LookupSpine.push_old;[do 2 apply under;component m|do 2 apply under;exact (PullResources.copy _ _ _ _ m look)|apply here].
Defined.
Definition first_line G P k F xs q (M:derives G (ready P)) (H:derives G (old P Maximum [xs;q])):
 derives G (line P (Succ k) (cell F xs) Zero q).
Proof.
 apply and_intro;apply imp_intro.
 - apply imp_intro;eapply LookupSpine.push_newest;[do 2 apply under;component M|do 2 apply under;exact (PullResources.copy _ _ _ _ M H)|apply here].
 - apply false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|];eapply transitive;[apply here|apply zero].
Defined.
Definition next_line G P k F xs i q (M:derives G (ready P)) (H:derives G (line P k F i q)):
 derives G (line P (Succ k) (cell F xs) (Succ i) q).
Proof.
 apply and_intro;apply imp_intro,imp_intro;eapply LookupSpine.push_old;
 [do 2 apply under;component M| |apply here|do 2 apply under;component M| |apply here].
 all:eapply imp_elim;[eapply imp_elim;[do 2 apply under;first [exact (and_left _ _ _ H)|exact (and_right _ _ _ H)]|
     apply ArithmeticDiscreteOrder.reflects,under,here]|eapply transitive;[apply LookupSpine.tail_bound|apply here]].
Defined.

Theorem extend G P k E F xs (M:derives G (ready P)) (K:derives G (policy P k E F)) :
 derives G (policy P (Succ k) (cell E xs) (cell F xs)).
Proof.
 apply ShiftLookup.make;intros J f i q mv look;rewrite ArithmeticBinaryConstructors.binary_rename in look |- *.
 pose (P':=map_terms (rn f) P);pose (e:=rn f E);pose (u:=rn f xs).
 pose proof (mv _ M) as m;rewrite ready_ren in m.
 pose proof (mv _ K) as pol;rewrite policy_ren in pol.
 eapply (cases_for _ _ lookup_group);[component m|exact look|].
 cbn [branches];split;[|split;[|exact tt]];unfold branch,ArithmeticQuantifierBlocks.raise;rewrite line_ren,ArithmeticBinaryConstructors.binary_rename.
 all:match goal with |- derives (?mat::ArithmeticBoundedQuantifierBlocks.context ?n ?v ?g) _ =>
   pose (lift:=enter g n v mat);pose (fr:=fun z=>n+z);
   pose proof (lift _ m) as m';rewrite ready_ren in m';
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
Print Assumptions extend.
