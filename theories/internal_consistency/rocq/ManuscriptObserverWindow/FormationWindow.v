(** Recheck formed domains and tokens in a fixed destination window whose
    size depends only on the displayed token. Source and destination may
    even use different raw tables: formation has no raw premises. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import RowInduction.
From ObserverExpansion Require Rows TokenFlow OriginalApp.
From PTSrk.SelfConsistency Require Import ArithmeticPairDeductions ArithmeticCallBounds ArithmeticTermTowerBounds
 ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticRelativeHornConstruction ArithmeticStructuralCallBounds ArithmeticFactTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation row W T:= (fact T(Succ W)).
(* Coordinates zero through three belong to the original observer. *)
Definition receiver (e:env):=And(ObservationProgram.model(e 4)(e 6)(e 7)(e 5))(Le(ArithmeticTermTowerBounds.iterate 500(e 8))(e 4)).
Definition test (b:bool):=Imp(Le(Var 0)(Var 9))(row(Var 5)(Var 6)(op true b)[Var 0]).
Lemma receiver_sub e:subst_formula e(receiver Var)=receiver e.
Proof. unfold receiver;cbn[subst_formula];unfold ObservationProgram.model;rewrite ArithmeticLeastModelSubstitution.least_subst,
 ArithmeticHornModelSubstitution.relative_operator_subst,ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma instance b e q:result test b e [q]=Imp(Le q(e 8))(row(e 4)(e 5)(op true b)[q]).
Proof. unfold result,test;cbn [subst_formula];rewrite fact_subst;reflexivity. Qed.
Local Ltac child G e I C idx b:=let c:=constr:(C idx _ _ eq_refl) in
  lazymatch type of c with derives _ (fact _ _ _ ?ys)=>let p:=fresh in
  pose proof(here_prior G true true test e _ b ys I eq_refl ltac:(first[apply ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound]) c) as p;
  rewrite instance in p;eapply imp_elim;[apply under;exact p|assumption] end.
Lemma scope_room G W B q (S:Rows.room G W B)(Bq:derives G(Le q B)):derives G(Le(invoke Scope[q])W).
Proof. assert (F:Rows.fits G B [q]) by (split;[exact Bq|exact tt]).
 eapply transitive;[Rows.charge G B [q] F (invoke Scope[Var 0])|exact S]. Qed.
Lemma collect:cases true true (receiver Var) test.
Proof.
 intros t k inc;destruct t,k;cbn [group In] in inc;try solve [exfalso;intuition discriminate];intros G e M C D I;
 rewrite receiver_sub in M;cbn[head_at source_head snd];rewrite instance;apply imp_intro.
 all:pose proof(and_left _ _ _ M) as mod0;pose proof(and_right _ _ _ M) as room.
 - eapply TokenFlow.ground;[apply under;exact mod0|eapply scope_room;[apply under;exact room|apply here]].
 - match goal with |-derives (?P::_) _=>pose proof(here G P) as bound end.
   assert (left:derives _ (Le(Var 0)(e 8))) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|exact bound]).
   assert (right:derives _ (Le(Var 1)(e 8))) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact bound]).
   eapply OriginalApp.arrow;[apply under;exact mod0|child G e I C 1 true|child G e I C 0 false|eapply scope_room;[apply under;exact room|exact bound]].
 - eapply Rows.nil_domain;[apply under;exact mod0|apply under;exact room|exact tt].
 - match goal with |-derives (?P::_) _=>pose proof(here G P) as bound end.
   assert (left:derives _ (Le(Var 0)(e 8))) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|exact bound]).
   assert (right:derives _ (Le(Var 1)(e 8))) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact bound]).
   eapply Rows.cons_domain;[apply under;exact mod0|apply under;exact room|repeat split;assumption|child G e I C 0 true|child G e I C 1 false].
Qed.
Definition parameters V H R m W T S n B:=with_fields [V;H;R;m;W;T;S;n;B](fun _=>Zero).
Theorem recheck G V H R m W T S n B b q (old:derives G(ObservationProgram.model V R m H))
 (new:derives G(ObservationProgram.model W S n T))(space:Rows.room G W B)(fit:derives G(Le q B))
 (r:derives G(row V H(op true b)[q])):derives G(row W T(op true b)[q]).
Proof.
 pose(e:=parameters V H R m W T S n B).
 assert (small:forall tag,bounded(test tag)) by (intro;apply bounded_imp;[apply bounded_le|apply fact_bounded]).
 pose proof(RowInduction.run true true (receiver Var) test small collect G e b [q] eq_refl old) as A.
 assert (bg:derives G(subst_formula e(receiver Var))) by (rewrite receiver_sub;exact(and_intro _ _ _ new space)).
 specialize(A bg r);rewrite instance in A;exact(imp_elim _ _ _ A fit).
Qed.
Print Assumptions recheck.
