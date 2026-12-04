(** A head declaration and the recursively selected older declaration use
    the same literal Shift row at the current lookup. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticInductionSyntax ArithmeticSubstitutionComposition ArithmeticCheckerFacts ArithmeticLookupViews ArithmeticNormalLookupValues
 ArithmeticTermTowerBounds ArithmeticBoundedQuantifierBlocks ArithmeticCallArguments ArithmeticCallBounds ArithmeticSourceModelWitnesses.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptErasureLifting Require Donor.
From ManuscriptHitLookup Require Import State.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Lemma depth G U H n m T (eq:derives G(Eq n m))(r:derives G(found U H n T)):derives G(found U H m T).
Proof. eapply(read_found _ _ _ _ _ _ r);intros J f mv y c;rewrite found_ren;apply(put _ _ _ _ _ y).
 eapply ArithmeticCallArguments.three_equal;[exact(mv _ eq)|apply eq_reflexivity|apply eq_reflexivity|exact c]. Qed.
Lemma lookup_cases G W R D A i T Z (raw:derives G(model W R(Succ W)))
 (look:derives G(lookup W R(TypingProgram.extend D A)i T))
 (head:forall J f,moves G J f->derives J(Donor.graph(rn f W)(rn f R)Zero(rn f A)(rn f T))->derives J(rename_formula f Z))
 (tail:forall J f,moves G J f->forall j t,derives J(lookup(rn f W)(rn f R)(rn f D)j t)->
 derives J(Donor.graph(rn f W)(rn f R)Zero t(rn f T))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply or_elim;[exact(ArithmeticLookupViews.lookup_view _ _ _ _ _ _ _ raw look)| |].
 - rewrite <-(ArithmeticInductionSyntax.rename_identity Z).
   apply(head _ (fun j=>j));[intros F h;rewrite ArithmeticInductionSyntax.rename_identity;apply under,h|].
   unfold Donor.graph;rewrite <-!ArithmeticSubstitutionComposition.term_variables,!ArithmeticEquality.subst_term_identity;eapply and_right,here.
 - eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|apply here].
   eapply(tail _ (fun j=>2+j) ltac:(intros F h;apply ArithmeticSourceModelWitnesses.under_block,under,h)(Var 0)(Var 1));
   [eapply and_left,and_right,here|eapply and_right,and_right,here].
Qed.
Lemma shift G e V H W R n t y T (F:derives G(frame e))(size:derives G(Le(Succ n)(e 0)))
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (code:derives G(erases V H n t y))(link:derives G(Donor.graph(e 3)(e 4)Zero t T)):
 derives G(found(e 5)(e 7)(Succ n)T).
Proof.
 pose(z:=e 0);pose(b:=it 2 z).
 assert(room:derives G(Le(Donor.width b)(e 5))).
 { eapply transitive;[apply Donor.width_height|]. unfold b;rewrite <-ArithmeticTermTowerBounds.iterate_add.
   exact(State.room _ _ F). }
 pose(tiny:=fun j=>transitive _ _ _ _ (Workspace.field _ _ _ _ _ j link)(w_fit _ _ F)).
 pose(before:=ArithmeticTermTowerBounds.sum_bound _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ size)(tiny 1)).
 pose(after:=ArithmeticTermTowerBounds.sum_bound _ _ _ _ size(tiny 2)).
 pose(active:=Donor.start _ _ _ _ _ b _ _ _ _ _ _ raw six(dst_raw _ _ F)(dst_six _ _ F)room before code).
 pose(next:=Donor.enter _ b _ _ _ _ _ _ Zero _ _ _ (dst_raw _ _ F)(dst_six _ _ F)room(old_raw _ _ F)
   before after(zero _ _)active link).
 eapply ex_elim;[exact next|];unfold shift_formula;rewrite found_ren;apply(put _ _ _ _ _ (Var 0)).
 eapply and_left,and_right,and_right,here.
Qed.
