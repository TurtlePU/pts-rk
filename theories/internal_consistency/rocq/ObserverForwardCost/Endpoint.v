(** One forward root beta contraction on actual observed and priced rows.
    Scratch tables can be allocated for arbitrary input tables. At a fixed
    receiver the same construction uses explicit sufficient window bounds. *)
From Stdlib Require Import List.
From ManuscriptObservationCost Require Import Construct.
From ManuscriptObserverWindow Require CostWindow.
From ObserverExpansion Require Rows.
From ObserverContraction Require Endpoint.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedBlockMapping ArithmeticCallBounds ArithmeticPairDeductions ArithmeticBinaryConstructors ArithmeticExponentLaws ArithmeticCallEnvelope ArithmeticEnvironmentLiftBudget ArithmeticAdditionCancellation ArithmeticAdditionOrder.
From PTSrk.FiniteObservations Require ArgumentSelection.
From ObserverSubstitution Require Import VariableWitness ShiftResources.
From ObserverForwardCost Require Import CostLinks Bank Grafted Redex.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation sh:=shift_term.
Local Abbreviation rn:=rename_term.
Local Abbreviation redex A b u:=(binary TApp (binary TLam A b) u).
Local Abbreviation obs_width:=ObserverContraction.Endpoint.width.
Definition cost_width T k:=Add (Payment.width T) (CostWindow.width k).
Definition returned T O Y K a E y q p k:=priced T O (Prices Y K k) a E y q p (Mul k k).
Theorem at_width G W R V H U K T O Y J a E A b u y q d p k
 (raw:derives G (model W R (Succ W))) (obs:derives G (ObservationProgram.model V R (Succ W) H))
 (cost:derives G (CostProgram.model U K)) (dest:derives G (ObservationProgram.model T R (Succ W) O))
 (destcost:derives G (CostProgram.model Y J)) (room:derives G (Le (obs_width W V) T))
 (space:derives G (Le (cost_width T k) Y))
 (cut:derives G (fact R (Succ W) Substitute [Zero;u;b;y]))
 (input:derives G (accepted V H U K true a E (redex A b u) q d p k)):
 derives G (returned T O Y J a E y q p k).
Proof.
 pose (B:=pair_term W V). pose (cfg:=Config (Tables W R V H T O B) (Prices Y J k)).
 pose (oldprice:=and_right _ _ _ input).
 assert (wfit:derives G (Le W B)) by (apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound).
 assert (vfit:derives G (Le V B)) by (apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound).
 pose (facts:=CostBounds.weight_bounds _ _ _ true _ _ _ _ cost oldprice).
 eapply (Redex.contract G cfg a E A b u y q d p);[|exact cut|exact (and_left _ _ _ input)|].
 - apply and_intro;[unfold models;repeat apply and_intro;first [exact raw|exact obs|exact dest|exact wfit|exact vfit|idtac]|apply and_intro;[exact room|]].
   + eapply transitive;[|exact room]. apply ArithmeticExponentLaws.monotone,ArithmeticCallEnvelope.level_monotone,ArithmeticEnvironmentLiftBudget.monotone,vfit.
   + apply and_intro;[exact destcost|apply and_intro].
     * eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact space].
     * eapply transitive;[exact (and_left _ _ _ (and_left _ _ _ facts))|exact (and_left _ _ _ (and_right _ _ _ facts))].
 - eapply (CostWindow.same_cost _ U K Y J k true);[exact cost|exact destcost|eapply transitive;[apply Redex.sum_right|exact space]|exact oldprice|apply reflexive].
Qed.
Definition with_cost T O a E y q p k:=let Y:=cost_width T k in BEx (ArithmeticFiniteSetActions.capacity (Succ Y))
 (And (CostProgram.model (sh Y) (Var 0)) (returned (sh T) (sh O) (sh Y) (Var 0) (sh a) (sh E) (sh y) (sh q) (sh p) (sh k))).
Definition output W R V a E y q p k:=let T:=obs_width W V in BEx (ArithmeticFiniteSetActions.capacity (Succ T))
 (And (ObservationProgram.model (sh T) (sh R) (Succ (sh W)) (Var 0)) (with_cost (sh T) (Var 0) (sh a) (sh E) (sh y) (sh q) (sh p) (sh k))).
Lemma accepted_ren V H U K b a E s q d p k f:rename_formula f (accepted V H U K b a E s q d p k)=
 accepted (rn f V) (rn f H) (rn f U) (rn f K) b (rn f a) (rn f E) (rn f s) (rn f q) (rn f d) (rn f p) (rn f k).
Proof. unfold accepted,ask,wt;cbn [rename_formula fst snd];rewrite !fact_rename;reflexivity. Qed.
Ltac shift_evidence mv h:=let z:=fresh in pose proof (mv _ h) as z;
 rewrite ?accepted_ren,?model_rename,?ArgumentSelection.model_rename,?CostProgram.model_ren,?fact_rename in z;
 cbn [rename_term map rename_formula] in z;rewrite ?ArithmeticBinaryConstructors.binary_rename in z;exact z.
Lemma allocate_cost G W R V H U K T O a E A b u y q d p k
 (raw:derives G (model W R (Succ W))) (obs:derives G (ObservationProgram.model V R (Succ W) H))
 (cost:derives G (CostProgram.model U K)) (dest:derives G (ObservationProgram.model T R (Succ W) O))
 (room:derives G (Le (obs_width W V) T)) (cut:derives G (fact R (Succ W) Substitute [Zero;u;b;y]))
 (input:derives G (accepted V H U K true a E (redex A b u) q d p k)):
 derives G (with_cost T O a E y q p k).
Proof.
 unfold with_cost;eapply (ArithmeticBoundedBlockMapping.map_block 1);[|exact (CostProgram.build G (cost_width T k))].
 apply and_intro;[apply here|]. match goal with |-derives (?mat::_) _=>pose (mv:=Rows.under_block 1 G (ArithmeticFiniteSetActions.capacity (Succ (cost_width T k))) mat) end.
 eapply (at_width _ (sh W) (sh R) (sh V) (sh H) (sh U) (sh K) _ _ _ _ _ _ (sh A) (sh b) (sh u) _ _ (sh d));
 [shift_evidence mv raw|shift_evidence mv obs|shift_evidence mv cost|shift_evidence mv dest|apply here|shift_evidence mv room|apply reflexive|shift_evidence mv cut|shift_evidence mv input].
Qed.
Theorem construct G W R V H U K a E A b u y q d p k
 (raw:derives G (model W R (Succ W))) (obs:derives G (ObservationProgram.model V R (Succ W) H))
 (cost:derives G (CostProgram.model U K)) (cut:derives G (fact R (Succ W) Substitute [Zero;u;b;y]))
 (input:derives G (accepted V H U K true a E (redex A b u) q d p k)):
 derives G (output W R V a E y q p k).
Proof.
 unfold output;eapply (ArithmeticBoundedBlockMapping.map_block 1);[|exact (ObservationProgram.build_table G (obs_width W V) R (Succ W))].
 apply and_intro;[apply here|]. match goal with |-derives (?mat::_) _=>pose (mv:=Rows.under_block 1 G (ArithmeticFiniteSetActions.capacity (Succ (obs_width W V))) mat) end.
 eapply (allocate_cost _ (sh W) (sh R) (sh V) (sh H) (sh U) (sh K) _ _ _ _ (sh A) (sh b) (sh u) _ _ (sh d));
 [shift_evidence mv raw|shift_evidence mv obs|shift_evidence mv cost|apply here|apply reflexive|shift_evidence mv cut|shift_evidence mv input].
Qed.
Definition sentence:=let W:=Var 15 in let R:=Var 14 in let V:=Var 13 in let H:=Var 12 in let U:=Var 11 in let K:=Var 10 in
 let a:=Var 9 in let E:=Var 8 in let A:=Var 7 in let b:=Var 6 in let u:=Var 5 in let y:=Var 4 in let q:=Var 3 in let d:=Var 2 in
 let p:=Var 1 in let k:=Var 0 in Nat.iter 16 All (Imp (model W R (Succ W)) (Imp (ObservationProgram.model V R (Succ W) H)
 (Imp (CostProgram.model U K) (Imp (fact R (Succ W) Substitute [Zero;u;b;y]) (Imp (accepted V H U K true a E (redex A b u) q d p k) (output W R V a E y q p k)))))).
Theorem universal:derives [] sentence.
Proof. do 16 apply all_intro;do 5 apply imp_intro;eapply construct;first [apply here|apply under,here|do 2 apply under;apply here|do 3 apply under;apply here|do 4 apply under;apply here]. Qed.
Print Assumptions at_width.
Print Assumptions construct.
Print Assumptions universal.
