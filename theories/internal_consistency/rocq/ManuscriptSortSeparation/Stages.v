(** Staged observations with externally chosen sort code, token, environment
    and mass. Only the witness and its measured cost change during replay. *)
From Stdlib Require Import List Lia.
From PTSrk.FiniteObservations Require Import ArithmeticEnvelope.
From ManuscriptObservationCost Require Import CostProgram.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptCostedContext Require Import BoundedPair.
From ManuscriptCostedTerminal Require MeasuredStages.
From ManuscriptArithmeticTransport Require Import ObservationGrid TraceActions ObserverTable BoundedObservation.
From PTSrk.SelfConsistency Require Import ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticBoundedClauseSyntax ArithmeticDiscreteOrder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation block:=ArithmeticBoundedQuantifierBlocks.exists_block.
Local Abbreviation scale:=ArithmeticEnvelope.scale. Local Abbreviation ceiling:=MeasuredStages.ceiling.
Definition row (p:nat->term)t d k:=CostProgram.accepted(p 0)(p 1)(p 2)(p 3)true(p 4)(p 5)t(p 6)d(p 7)k.
Definition charged p j t d k:=And(row p t d k)(Le(scale k)(ceiling j)).
Definition seen p j t:=block 2(p 2)(charged(map_terms(up 2)p)(up 2 j)(up 2 t)(Var 1)(Var 0)).
Lemma ch_ren p j t d k f:rename_formula f(charged p j t d k)=charged(map_terms(rn f)p)(rn f j)(rn f t)(rn f d)(rn f k).
Proof. unfold charged,row;cbn [rename_formula];rewrite BoundedPair.accepted_ren;reflexivity. Qed.
Lemma ch_sub p j t d k s:subst_formula s(charged p j t d k)=charged(map_terms(st s)p)(st s j)(st s t)(st s d)(st s k).
Proof. unfold charged,row;cbn [subst_formula];rewrite BoundedPair.accepted_sub;reflexivity. Qed.
Lemma seen_ren p j t f:rename_formula f(seen p j t)=seen(map_terms(rn f)p)(rn f j)(rn f t).
Proof. unfold seen;rewrite ArithmeticBoundedClauseSyntax.block_rename,ch_ren;unfold charged,row,map_terms;
 rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma seen_sub p j t s:subst_formula s(seen p j t)=seen(map_terms(st s)p)(st s j)(st s t).
Proof. unfold seen;rewrite BoundedObservation.block_sub,ch_sub;unfold charged,row,map_terms;
 rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma seen_ext p q j t (same:forall i,p i=q i):seen p j t=seen q j t.
Proof. unfold seen,charged,row,map_terms;rewrite !same;reflexivity. Qed.
Lemma small p j t:bounded(seen p j t).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded;unfold charged,row,CostProgram.accepted,CostProgram.ask,CostProgram.wt;
 cbn [fst snd];repeat first[apply fact_bounded|apply bounded_and|apply bounded_le]. Qed.
Definition predicate:=ObservationGrid.Predicate seen seen_ren seen_sub small seen_ext.
Lemma put G p j t d k (ob:derives G(row p t d k))(payment:derives G(Le(scale k)(ceiling j))):derives G(seen p j t).
Proof. unfold seen;eapply(ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>nth i[k;d]Zero)).
 - pose proof(and_right _ _ _ ob)as weight;intros [|[|i]] h;try lia;apply ArithmeticDiscreteOrder.reflects;
   [exact(field_bound _ _ _ _ _ 3 weight)|exact(field_bound _ _ _ _ _ 1 weight)].
 - rewrite ch_sub;unfold charged,row,map_terms;rewrite !ArithmeticLocalAssignments.assign_up;apply and_intro;assumption.
Qed.
Lemma view G p j t Z (D:derives G(seen p j t))
 (use:forall J f d k,TypingViews.moves G J f->derives J(row(map_terms(rn f)p)(rn f t)d k)->
 derives J(Le(scale k)(ceiling(rn f j)))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact D].
 apply(use _ (fun i=>2+i)(Var 1)(Var 0));[intros A r;apply under,ArithmeticBoundedQuantifierBlocks.push,r|eapply and_left;apply here|eapply and_right;apply here]. Qed.
Lemma grow G p i j t (B:derives G(Le i j))(D:derives G(seen p i t)):derives G(seen p j t).
Proof. eapply view;[exact D|];intros J f d k mv row0 price0;rewrite seen_ren;eapply put;[exact row0|].
 eapply transitive;[exact price0|apply MeasuredStages.ceiling_order;exact(mv _ B)]. Qed.
Lemma monotone_at G p V M F i j t (R:derives G(represents predicate p V M F))(B:derives G(Le i j))
 (J:derives G(Le j M))(T:derives G(state F i t)):derives G(state F j t).
Proof. pose proof(ObservationGrid.read _ _ _ _ _ _ _ _ R T)as old.
 eapply ObservationGrid.write;[exact R|exact J|exact(and_left _ _ _ (and_right _ _ _ old))|].
 eapply grow;[exact B|exact(and_right _ _ _ (and_right _ _ _ old))]. Qed.
Lemma monotonic G p V M F (R:derives G(represents predicate p V M F)):derives G(TraceActions.monotonic F M).
Proof. pose proof(ObserverTable.push 3 _ _ R)as r;unfold ArithmeticQuantifierBlocks.raise in r;rewrite represents_ren in r.
 apply ObserverTable.close_all;do 3 apply imp_intro;eapply monotone_at;
 [do 3 apply under;exact r|do 2 apply under;apply here|apply under,here|apply here]. Qed.
