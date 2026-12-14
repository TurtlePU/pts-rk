(** Two physical child proofs with independent equality classifiers Y and Z.
    The same measured occurrence of the middle subject is offered to both. *)
From Stdlib Require Import Arith.PeanoNat List Lia.
From ManuscriptAnnotatedHandlers Require Slot Select Turn Join.
From ManuscriptAnnotatedEquality Require Fold Query Clock.
From ManuscriptFinalConv Require Evidence.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFullCutApplication Require Choices.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation t:=Query.trace.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Record leg G(e:env)c d C s r X p:Type:=Leg {
 strict:le G(Succ p)c;
 row:derives G(fact(e 1)(Succ(e 0))Tree[p;ej d C s r X]);
 ih:derives G(Query.task e p(ej d C s r X))
}.
Definition move G J f e c d C s r X p(m:mv G J f)(leg0:leg G e c d C s r X p):
 leg J(act f e)(rn f c)(rn f d)(rn f C)(rn f s)(rn f r)(rn f X)(rn f p).
Proof.
 destruct leg0 as [cut raw past]. constructor;[exact(m _ cut)| |].
 - pose proof(Slot.tree_ren _ _ _ _ _ _ m raw)as tr;rewrite ArithmeticTypedSourceApplicationRules.ej_rename in tr;exact tr.
 - pose proof(m _ past)as known;rewrite Slot.task_ren,ArithmeticTypedSourceApplicationRules.ej_rename in known;exact known.
Qed.
Theorem at_three G e c d C s m r Y Z p q n A B F z (world:Fold.world G e)
 (lhs:leg G e c d C s m Y p)(rhs:leg G e c d C m r Z q)
 (num:derives G(fact(t e 1)(Succ(t e 0))Natural[d;n]))(cap:le G c(t e 8))(mark:derives G(Clock.mark(t e)c z))
 (rw:le G z(e 3))(sw:le G z(e 5))
 (L:Agreement.occurrence G(t e)(e 2)d C s A)(M:Agreement.occurrence G(t e)(e 2)d C m B)
 (R:Agreement.occurrence G(t e)(e 2)d C r F):derives G(Evidence.packet(e 5)(e 6)z n A F).
Proof.
 destruct lhs as [lcut lrow ltask].
 eapply(Select.child G e c p d C s m Y n A B z 674 _ ltac:(vm_compute;lia)world lrow ltask lcut cap mark rw sw num L M).
 intros J f u y slack fee first;rewrite Evidence.moved.
 pose(w:=Fold.move _ _ _ _ u world).
 destruct(move _ _ _ _ _ _ _ _ _ _ _ u rhs)as [rcut rrow rtask].
 pose proof(u _ num)as dn;rewrite fact_rename in dn.
 pose proof(u _ mark)as at_c;rewrite Clock.mark_ren in at_c.
 pose(b:=Choices.occurrence_move _ _ _ _ _ _ _ _ _ u M). pose(right:=Choices.occurrence_move _ _ _ _ _ _ _ _ _ u R).
 pose(nfit:=transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 num)(ArithmeticTermTowerBounds.increasing 674 G(t e 0))).
 assert(fields:forall x,le G x(it 674(t e 0))->le J(rn f x)y).
 { intros x small;pose proof(u _ small)as h;cbn [rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h.
   exact(transitive _ _ _ _ h slack). }
 eapply(Select.child J(act f e)(rn f c)(rn f q)(rn f d)(rn f C)(rn f m)(rn f r)(rn f Z)(rn f n)(rn f B)(rn f F)
  (rn f z)674 _ ltac:(vm_compute;lia)w rrow rtask rcut(u _ cap)at_c(u _ rw)(u _ sw)dn b right).
 intros I g v y' base fee' second;rewrite Evidence.moved.
 pose(w':=Fold.move _ _ _ _ v w). pose proof(v _ first)as previous;rewrite Evidence.moved in previous.
 pose proof(v _ fee)as paid;cbn [rename_formula]in paid;rewrite ArithmeticTermTowerBounds.iterate_rename in paid.
 eapply Join.digits;[exact(Fold.receiver _ _ w')|exact(Fold.six _ _ w')|exact previous|exact second|
   exact(v _ (fields _ nfit))|exact(v _ (fields _ (Turn.full _ _ _ _ _ _ L)))|
   exact(v _ (fields _ (Turn.full _ _ _ _ _ _ M)))|exact(v _ (fields _ (Turn.full _ _ _ _ _ _ R)))|
   exact paid|exact fee'|exact(v _ (u _ sw))].
Qed.
Print Assumptions at_three.
