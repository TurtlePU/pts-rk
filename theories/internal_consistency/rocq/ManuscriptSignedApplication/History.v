(** Query the induction history at an actual, strictly smaller equality key
    in the original checker. The two measured typing proofs may be larger. *)
From Stdlib Require Import List Lia.
From ManuscriptAnnotatedEquality Require Clock Query Fold Client.
From ManuscriptFinalConv Require Evidence.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFullCutApplication Require Choices.
From ManuscriptArithmeticDecoration Require TagPackets Storage.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticTypedSourceApplicationRules
 ArithmeticSourcePremiseInduction ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticDiscreteOrder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation t:=Query.trace.
Lemma sum G k a b z(A:le G(it(k+2)a)z)(B:le G(it(k+2)b)z):le G(it k(Add a b))z.
Proof.
 rewrite !ArithmeticTermTowerBounds.iterate_add in A,B.
 eapply or_elim;[exact(ArithmeticDiscreteOrder.compare G a b)| |].
 - eapply transitive;[apply ArithmeticTermTowerBounds.monotone,ArithmeticTermTowerBounds.sum_bound;[apply here|apply reflexive]|apply under,B].
 - eapply transitive;[apply ArithmeticTermTowerBounds.monotone,ArithmeticTermTowerBounds.sum_bound;[apply reflexive|apply ArithmeticCallBounds.forget_successor,here]|apply under,A].
Qed.
Lemma ceiling G b:le G(Storage.ceiling b)(it 256 b).
Proof. eapply transitive;[exact(ArithmeticTermTowerBounds.expression_bound (Storage.ceiling(Var 0)) G(fun _=>b)b(fun _=>reflexive _ _))|].
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. Qed.
Definition mark_room:=700.
Definition reserve G e c z(w:Fold.world G e)(bound:le G c(t e 8))(mark:derives G(Clock.mark(t e)c z)):
 le G(it 678(Storage.ceiling(t e 0)))z.
Proof.
 eapply transitive;[apply ArithmeticTermTowerBounds.monotone,ceiling|].
 exact(Clock.positive G(t e)c(678+256)z ltac:(vm_compute;lia)(Agreement.entry _ _ _(Fold.trace _ _ w))bound mark).
Qed.
Theorem at_child G e c p d D s r T n A B z Z (world:Fold.world G e)
 (history:derives G(Fold.history e c))(cap:le G c(t e 8))(mark:derives G(Clock.mark(t e)c z))
 (rw:le G z(e 3))(sw:le G z(e 5))(strict:le G(Succ p)c)
 (tree:derives G(fact(e 1)(Succ(e 0))Tree[p;ej d D s r T]))
 (depth:derives G(fact(t e 1)(Succ(t e 0))Natural[d;n]))
 (left:Agreement.occurrence G(t e)(e 2)d D s A)(right:Agreement.occurrence G(t e)(e 2)d D r B)
 (use:forall J f,mv G J f->forall y,le J(it mark_room y)(rn f z)->
 derives J(Evidence.packet(rn f(e 5))(rn f(e 6))y(rn f n)(rn f A)(rn f B))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(task:=Fold.child _ _ _ _ _ history strict tree).
 eapply(Clock.child G(t e)c p mark_room z Z ltac:(vm_compute;lia)
   (Agreement.entry _ _ _(Fold.trace _ _ world))cap strict mark).
 intros J f m y digit _ room;apply(use J f m y room).
 pose proof(m _ tree)as tr;rewrite fact_rename in tr;cbn [map]in tr;rewrite ArithmeticTypedSourceApplicationRules.ej_rename in tr.
 pose proof(m _ depth)as dn;rewrite fact_rename in dn.
 pose proof task as known;rewrite <-Query.value in known;pose proof(m _ known)as rec;
 rewrite ArithmeticSourcePremiseInduction.result_rename,Query.value,ArithmeticTypedSourceApplicationRules.ej_rename in rec.
 pose(early:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing mark_room J y)room).
 eapply(Client.at_stage J(act f e)(rn f p)(rn f d)(rn f D)(rn f s)(rn f r)(rn f T)(rn f n)(rn f A)(rn f B)y tr dn).
 - exact(Choices.occurrence_move _ _ _ _ _ _ _ _ _ m left).
 - exact(Choices.occurrence_move _ _ _ _ _ _ _ _ _ m right).
 - exact(m _ (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ strict)cap)).
 - exact digit.
 - exact(transitive _ _ _ _ early(m _ rw)).
 - exact(transitive _ _ _ _ early(m _ sw)).
 - exact rec.
Qed.
Print Assumptions at_child.
