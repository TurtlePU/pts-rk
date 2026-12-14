(** Actual component histories of a greedy pass sequence starting at a
    product or abstraction obtained by raw substitution. Both children use
    the same length and the same projected pass model. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticNormalHistorySyntax ArithmeticNormalHistoryConstructors ArithmeticParallelPassObservation
 ArithmeticGreedyProductProjection ArithmeticGreedyProductExposure ArithmeticLambdaWorkerProfile ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticDomainSyntax ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticSubstitutionNodeView ArithmeticFusedZeroFrameWitnesses
 ArithmeticParallelPassNodeView ArithmeticParallelPassViewSyntax ArithmeticTypedSourceParallelContractum ArithmeticFactTransport ArithmeticCallBounds ArithmeticNormalHistoryTraversal.
Module ArithmeticProductResidualHistories.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation projected:=ArithmeticGreedyProductProjection.projected.
Local Abbreviation fields:=ArithmeticGreedyProductProjection.fields.
Local Abbreviation next0:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation node:=ArithmeticSubstitutionNodeView.point.
Local Abbreviation sub W R k x t y:=(fact R (Succ W) Substitute [k;x;t;y]).
Local Ltac composed:=rewrite <-ArithmeticDomainSyntax.rename_formula_comp.
Local Ltac flatten H:=repeat rewrite ArithmeticEquality.rename_term_comp in H.
Module Binder.
Section Constructors.
Variable abstraction:bool.
Local Abbreviation mode:=(ArithmeticParallelPassNodeView.binder_kind abstraction).
Local Abbreviation symbol:=(tag mode).
Definition from_history G p n A B t u r L X (P:derives G (frame p)) (E:derives G (Eq t (binary symbol A B))) (H:derives G (hist (p 0)(p 5) n t u r L))
 (use:forall J f q a b h k,ext G J f->derives J (frame q)->derives J ((ArithmeticGreedyProductProjection.Binder.fields symbol) (q 0)(q 5)(rn f n)(rn f A)(rn f B)(rn f u)(rn f r) a b h k)->derives J (rename_formula f X)):derives G X.
Proof.
 assert (src:derives G (hist (p 0)(p 5) n (binary symbol A B) u r L)).
 { apply and_intro;[eapply and_left;exact H|apply and_intro;[eapply and_left;eapply and_right;exact H|apply and_intro;[eapply ArithmeticNormalHistorySyntax.initial;exact H|apply and_intro;[|eapply ArithmeticNormalHistorySyntax.trace_rows;exact H]]]].
   eapply ArithmeticLambdaWorkerProfile.digit_value;[exact E|eapply ArithmeticNormalHistorySyntax.last;exact H]. }
 eapply (ArithmeticGreedyProductExposure.Binder.project abstraction);[exact P|exact src|];intros J f q m Q proj.
 eapply (ArithmeticGreedyProductProjection.Binder.open_projected symbol);[exact proj|];intros K g a b h k k0 all;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use K (fun i=>g(f i)) (ren g q) a b h k (join _ _ _ _ _ m k0));[pose proof (k0 _ Q) as mm;rewrite ArithmeticParallelPassObservation.frame_rename in mm;exact mm|flatten all;exact all].
Qed.
Definition from_prefix G p n A B t u r X (P:derives G (frame p)) (E:derives G (Eq t (binary symbol A B))) (H:derives G (pre (p 0)(p 5) n t u r))
 (use:forall J f q a b h k,ext G J f->derives J (frame q)->derives J ((ArithmeticGreedyProductProjection.Binder.fields symbol) (q 0)(q 5)(rn f n)(rn f A)(rn f B)(rn f u)(rn f r) a b h k)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply ex_elim;[exact H|];match goal with |-derives (?U::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G U);pose proof (and_right _ _ _ (here K U)) as path end.
 pose proof (m _ P) as pm;rewrite ArithmeticParallelPassObservation.frame_rename in pm.
 pose proof (m _ E) as eq;cbn [rename_formula] in eq;rewrite binary_rename in eq.
 eapply (from_history _ (ren S p) (rn S n)(rn S A)(rn S B)(rn S t)(rn S u)(rn S r)(Var 0));[exact pm|exact eq|exact path|].
 intros J f q a b h k mv fr all;unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use J (fun i=>f(S i)) q a b h k (join _ _ _ _ _ m mv));[exact fr|flatten all;exact all].
Qed.
Definition branches W R q n k x A B u r lift d e a b h l:=And (fact R (Succ W) Shift [Zero;x;lift])
 (And (sub W R k x A d) (And (sub W R (Succ k) lift B e) ((ArithmeticGreedyProductProjection.Binder.fields symbol) (q 0)(q 5) n d e u r a b h l))).
Lemma branches_ren W R q n k x A B u r lift d e a b h l f:rename_formula f (branches W R q n k x A B u r lift d e a b h l)=
 branches (rn f W)(rn f R)(ren f q)(rn f n)(rn f k)(rn f x)(rn f A)(rn f B)(rn f u)(rn f r)(rn f lift)(rn f d)(rn f e)(rn f a)(rn f b)(rn f h)(rn f l).
Proof. unfold branches;cbn [rename_formula];rewrite !fact_rename,(ArithmeticGreedyProductProjection.Binder.fields_rename symbol);reflexivity. Qed.
Definition from_node G p W R n k x A B y u r d e lift X (P:derives G (frame p)) (N:derives G (node mode R (Succ W) k x A B y d e lift))
 (H:derives G (pre (p 0)(p 5) n y u r))
 (use:forall J f q a b h l,ext G J f->derives J (frame q)->derives J (branches (rn f W)(rn f R) q (rn f n)(rn f k)(rn f x)(rn f A)(rn f B)(rn f u)(rn f r)(rn f lift)(rn f d)(rn f e) a b h l)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply from_prefix;[exact P|eapply and_left;exact N|exact H|];intros J f q a b h l m fr hh.
 eapply (use _ _ q a b h l m fr);pose proof (m _ N) as nn;rewrite ArithmeticSubstitutionNodeView.point_rename in nn.
 apply and_intro;[destruct abstraction;eapply and_left;eapply and_right;exact nn|].
 apply and_intro;[eapply and_left;do 2 eapply and_right;exact nn|].
 apply and_intro;[destruct abstraction;do 3 eapply and_right;exact nn|exact hh].
Qed.
Definition observe G p W R n k x A B y u r X (P:derives G (frame p)) (M:derives G (model W R (Succ W))) (S0:derives G (sub W R k x (binary symbol A B) y))
 (H:derives G (pre (p 0)(p 5) n y u r))
 (use:forall J f q lift d e a b h l,ext G J f->derives J (frame q)->derives J (branches (rn f W)(rn f R) q (rn f n)(rn f k)(rn f x)(rn f A)(rn f B)(rn f u)(rn f r) lift d e a b h l)->derives J (rename_formula f X)):derives G X.
Proof.
 pose proof (ArithmeticSubstitutionNodeView.node_view _ mode W R k x A B y M S0) as choice.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact choice];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?U::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 3 G W U);pose proof (here K U) as raw end.
 set (f:=fun i=>3+i);pose proof (m _ P) as pm;rewrite ArithmeticParallelPassObservation.frame_rename in pm.
 pose proof (m _ H) as hh;rewrite ArithmeticLambdaWorkerProfile.prefix_rename in hh.
 eapply (from_node _ (ren f p)(rn f W)(rn f R)(rn f n)(rn f k)(rn f x)(rn f A)(rn f B)(rn f y)(rn f u)(rn f r)(Var 2)(Var 1)(Var 0));[exact pm|exact raw|exact hh|].
 intros J g q a b h l mv fr br;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use J (fun i=>g(f i)) q (rn g (Var 0))(rn g (Var 2))(rn g (Var 1)) a b h l (join _ _ _ _ _ m mv) fr);flatten br;exact br.
Qed.
Theorem next G p n t A B x u r L X (P:derives G (frame p)) (E:derives G (Eq t (binary symbol A B)))
 (H:derives G (next0 p n t x L r u))
 (use:forall J f q lift d e a b h l,ext G J f->derives J (frame q)->
 derives J (branches (rn f (p 2))(rn f (p 1)) q (rn f n) Zero (rn f x)(rn f A)(rn f B)(rn f u)(rn f r) lift d e a b h l)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply ex_elim;[exact H|];match goal with |-derives (?U::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G U);pose proof (and_right _ _ _ (here K U)) as nv end.
 pose proof (m _ P) as pm;rewrite ArithmeticParallelPassObservation.frame_rename in pm.
 pose proof (m _ E) as eq;cbn [rename_formula] in eq;rewrite binary_rename in eq.
 eapply (observe _ (ren S p)(rn S (p 2))(rn S (p 1))(rn S n) Zero (rn S x)(rn S A)(rn S B)(Var 0)(rn S u)(rn S r)).
 - exact pm.
 - eapply and_left;exact pm.
 - eapply ArithmeticFactTransport.transport;[|eapply and_left;eapply and_right;exact nv];repeat first [split|exact tt|apply eq_reflexivity|exact eq].
 - do 2 eapply and_right;exact nv.
 - intros J f q lift d e a b h l mv fr br;unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   eapply (use J (fun i=>f(S i)) q lift d e a b h l (join _ _ _ _ _ m mv) fr);flatten br;exact br.
Qed.
End Constructors.
End Binder.
Definition from_history:=Binder.from_history false.
Definition from_prefix:=Binder.from_prefix false.
Definition branches:=Binder.branches false.
Definition branches_ren:=Binder.branches_ren false.
Definition from_node:=Binder.from_node false.
Definition observe:=Binder.observe false.
Definition next:=Binder.next false.
End ArithmeticProductResidualHistories.
Print Assumptions ArithmeticProductResidualHistories.observe.
Print Assumptions ArithmeticProductResidualHistories.next.
