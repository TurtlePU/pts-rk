(** The stage is determined by the height of this occurrence. Its actual
    proof code pays for the fields of the displayed judgment. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptUntaggedEquality Require Import Occurrence.
From ManuscriptUntaggedEquality Require OccurrenceRows StagePacket.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptPassRounds Require RoundLogic.
From PTSrk.SelfConsistency Require Import ArithmeticSourcePremiseInduction ArithmeticUniversalBlocks
 ArithmeticDigitSubstitution ArithmeticEquality ArithmeticFiniteChoiceConstruction ArithmeticLocalAssignments ArithmeticPairDeductions ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticFormulaSubstitution ArithmeticFiniteSetActions ArithmeticCallBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation sh:=shift_term.
Definition point e proof j h:=Imp(Depth.tree(e 18)(e 19)proof h)(Occurrence.task e h j).
Definition all_heights (e:nat->term) proof j:=BAll(e 8)(point(act S e)(sh proof)(sh j)(Var 0)).
Definition invariant:=all_heights(fun i=>Var(2+i))(Var 1)(Var 0).

Lemma point_sub e p j h s:subst_formula s(point e p j h)=
 point(RoundLogic.mapped(subst_term s)e)(subst_term s p)(subst_term s j)(subst_term s h).
Proof. unfold point,Depth.tree,Depth.row;cbn[subst_formula];rewrite fact_subst,Occurrence.task_sub;reflexivity. Qed.
Lemma point_ext e e' p j h (same:forall i,e i=e' i):point e p j h=point e' p j h.
Proof.
 unfold point;apply (f_equal2 Imp).
 - exact(f_equal2 (fun V H=>Depth.tree V H p h)(same 18)(same 19)).
 - exact(eq_trans (eq_sym(Occurrence.at_occurrence e h j))
     (eq_trans (ArithmeticSourcePremiseInduction.result_ext Occurrence.schema e e' h j same)
       (Occurrence.at_occurrence e' h j))).
Qed.
Local Opaque point Occurrence.task.
Lemma heights_sub e p j s:subst_formula s(all_heights e p j)=
 all_heights(RoundLogic.mapped(subst_term s)e)(subst_term s p)(subst_term s j).
Proof.
 unfold all_heights,BAll;cbn[subst_formula];rewrite point_sub,!ArithmeticDigitSubstitution.lift_shift.
 refine (f_equal All (f_equal (Imp _) _)). apply point_ext.
 intro i;apply ArithmeticDigitSubstitution.lift_shift.
Qed.
Lemma at_proof e p j:ArithmeticSourcePremiseInduction.result invariant e p j=all_heights e p j.
Proof. unfold ArithmeticSourcePremiseInduction.result,invariant;rewrite heights_sub;reflexivity. Qed.
Local Transparent point.
Lemma bounded_invariant:bounded invariant.
Proof.
 apply bounded_all,bounded_imp;[apply fact_bounded|].
 rewrite <-Occurrence.at_occurrence;apply ArithmeticFiniteSetActions.substitution_bounded,Occurrence.small.
Qed.
Lemma use_height G e p j h (I:derives G(all_heights e p j))(fits:derives G(Le h(e 8)))
 (depth:derives G(Depth.tree(e 18)(e 19)p h)):derives G(Occurrence.task e h j).
Proof.
 pose proof(all_elim G _ h I)as d.
 unfold inst in d;cbn[subst_formula]in d;rewrite point_sub, !ArithmeticEquality.instantiate_shift_term in d.
 unfold point,Depth.tree,Depth.row,act,RoundLogic.mapped in d;rewrite !ArithmeticEquality.instantiate_shift_term in d.
 eapply ArithmeticFiniteChoiceConstruction.same_formula;[exact(imp_elim _ _ _ (imp_elim _ _ _ d fits) depth)|].
 rewrite <-!Occurrence.at_occurrence;apply ArithmeticSourcePremiseInduction.result_ext.
 intro i;apply ArithmeticEquality.instantiate_shift_term.
Qed.

Lemma publish G e p j
 (use:forall J f k,mv G J f->derives J(Le k(rename_term f(e 8)))->
  derives J(Depth.tree(rename_term f(e 18))(rename_term f(e 19))(rename_term f p)k)->
  derives J(Occurrence.task(act f e) k(rename_term f j))):derives G(all_heights e p j).
Proof. apply all_intro,imp_intro,imp_intro;apply(use _ S (Var 0));
 [intros A a;do 2 apply under;apply renaming,a|apply under,here|apply here]. Qed.

Local Ltac field_bound :=
 first[apply reflexive|lazymatch goal with |- derives ?G (Le ?s (pair_term ?l ?r))=>
 first[eapply (transitive G s l _);[field_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound]|
       eapply (transitive G s r _);[field_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]] end].
Theorem read G e p r d D x y A n z (I:derives G(all_heights e p(ej d D x y A)))
 (depth:derives G(Depth.tree(e 18)(e 19)p r))
 (tree:derives G(fact(e 1)(Succ(e 0))Tree[p;ej d D x y A]))
 (num:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))(rank:derives G(Le r(e 8)))
 (bound:derives G(Le z(e 12)))(digit:derives G(ArithmeticBoundedDigits.digitF(e 14)(e 13)(Occurrence.position e r)z)):
 derives G(OccurrenceRows.packet e z n x y).
Proof.
 pose(a:=fun i=>nth i[d;D;x;y;A;n;z]Zero).
 assert(bill:forall i,i<7->derives G(Le(a i)(Occurrence.limit e))).
 { intros [|[|[|[|[|[|[|i]]]]]]] ok;try lia;cbn[a nth].
   7:exact(transitive _ _ _ _ bound(ArithmeticDigitBounds.extend_left _ _ _)).
   all:eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
   6:exact(Payment.within _ _ _ _ _ 1 num).
   all:eapply transitive;[|exact(Payment.within _ _ _ _ _ 1 tree)].
   all:cbn[nth];unfold ej,unary;field_bound. }
 pose proof(ArithmeticUniversalBlocks.assigned 7 G(Occurrence.limit e)_ a bill(use_height _ _ _ _ _ I rank depth))as proof.
 rewrite Occurrence.branch_sub in proof;unfold Occurrence.branch,Occurrence.test,Occurrence.sites,Occurrence.position,RoundLogic.mapped in proof.
 cbn beta in proof;rewrite !ArithmeticLocalAssignments.assign_up in proof.
 eapply imp_elim;[exact proof|apply and_intro;[apply eq_reflexivity|]].
 exact(and_intro _ _ _ num(and_intro _ _ _ rank digit)).
Qed.
Print Assumptions read.
