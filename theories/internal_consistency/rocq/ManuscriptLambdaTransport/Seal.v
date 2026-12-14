(** Price one contextual lift from the body child. Each parent supplies a
    genuine erasure of its independently selected full abstraction. *)
From Stdlib Require Import Arith.PeanoNat List Lia.
From ManuscriptLambdaTransport Require Erased.
From ManuscriptAnnotatedHandlers Require Select Visits.
From ManuscriptAnnotatedEquality Require Fold Query Clock.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFinalConv Require Evidence.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation t:=Query.trace.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation packet e z n X Y:=(Evidence.packet(e 5)(e 6)z n X Y).
Local Abbreviation code e n X x:=(fact(e 6)(Succ(e 5))Code[n;X;x]).
Record endpoints G (e:env) n X Y A B l r x y:=Endpoints {
 first:derives G(code e n X x); second:derives G(code e n Y y);
 left:derives G(Eq(lam A l)X);right:derives G(Eq(lam B r)Y)
}.
Lemma move G J f e n X Y A B l r x y(m:mv G J f)(endpts:endpoints G e n X Y A B l r x y):
 endpoints J(act f e)(rn f n)(rn f X)(rn f Y)(rn f A)(rn f B)(rn f l)(rn f r)(rn f x)(rn f y).
Proof.
 destruct endpts as [L R sl sr];constructor.
 - pose proof(m _ L)as h;rewrite fact_rename in h;exact h.
 - pose proof(m _ R)as h;rewrite fact_rename in h;exact h.
 - pose proof(m _ sl)as h;cbn [rename_formula]in h;rewrite ArithmeticBinaryConstructors.binary_rename in h;exact h.
 - pose proof(m _ sr)as h;cbn [rename_formula]in h;rewrite ArithmeticBinaryConstructors.binary_rename in h;exact h.
Qed.
Theorem from_child G e c p d C s r T n A B X Y l u x y z
 (w:Fold.world G e)(leg:Visits.leg G e c d C s r T p)(num:derives G(fact(t e 1)(Succ(t e 0))Natural[d;Succ n]))
 (cap:le G c(t e 8))(mark:derives G(Clock.mark(t e)c z))(rw:le G z(e 3))(sw:le G z(e 5))
 (L:Agreement.occurrence G(t e)(e 2)d C s l)(R:Agreement.occurrence G(t e)(e 2)d C r u)
 (P:endpoints G e n X Y A B l u x y):derives G(packet e z n X Y).
Proof.
 destruct leg as [cut tr ih];eapply(Select.child G e c p d C s r T(Succ n)l u z 674 _ ltac:(vm_compute;lia)
   w tr ih cut cap mark rw sw num L R).
 intros J f m b base fee child;rewrite Evidence.moved. pose(w0:=Fold.move _ _ _ _ m w).
 pose(P0:=move _ _ _ _ _ _ _ _ _ _ _ _ _ m P).
 pose(cost:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(Payment.within _ _ _ _ _ 1 num))
   (ArithmeticTermTowerBounds.increasing 674 G(t e 0))).
 pose proof(m _ cost)as small;cbn [rename_formula]in small;rewrite ArithmeticTermTowerBounds.iterate_rename in small.
 eapply(Evidence.read _ _ _ _ _ _ _ _ child);intros I g h a b' ep rows;rewrite Evidence.moved.
 pose(w1:=Fold.move _ _ _ _ h w0). destruct(move _ _ _ _ _ _ _ _ _ _ _ _ _ h P0)as [c1 c2 s1 s2].
 pose proof(h _ fee)as paid;cbn [rename_formula]in paid;rewrite ArithmeticTermTowerBounds.iterate_rename in paid.
 eapply Erased.write;[exact(Fold.receiver _ _ w1)|exact(Fold.six _ _ w1)|exact c1|exact c2|exact s1|exact s2|exact rows|
   exact(h _ (transitive _ _ _ _ small base))|exact paid|exact(h _ (m _ rw))|exact(h _ (m _ sw))].
Qed.
Print Assumptions from_child.
