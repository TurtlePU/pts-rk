(** Pay the depth and the two selected full terms from the child's digit.
    The signed witness comes from its physical equality, in the same table. *)
From Stdlib Require Import Arith.PeanoNat List Lia.
From ManuscriptAnnotatedHandlers Require Slot Select.
From ManuscriptAnnotatedEquality Require Fold Query.
From ManuscriptFinalChild Require Receiver.
From ManuscriptSignedLogical Require Logical.
From ManuscriptFinalConv Require Evidence.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation t:=Query.trace.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation tr e p j:=(fact(e 1)(Succ(e 0))Tree[p;j]).
Lemma full G e d C s A (o:Agreement.occurrence G(t e)(e 2)d C s A):le G A(it 674(t e 0)).
Proof.
 eapply transitive;[exact(Payment.within _ _ _ _ _ 1(Agreement.tagged _ _ _ _ _ _ _ o))|].
 eapply transitive;[apply Receiver.tags|apply ArithmeticTermTowerBounds.height_monotone;lia].
Qed.
Definition reverse_rows:=forall G W R V H n A B z b x y ep,
 derives G(model W R(Succ W))->derives G(TypingProgram.model V R(Succ W)H)->
 derives G(Evidence.rows V H b n A B x y ep)->le G n b->le G A b->le G B b->
 le G(it 674 b)z->le G z V->derives G(Evidence.packet V H z n B A).
Lemma reverse_packet (write:reverse_rows) G e n A B z b (world:Fold.world G e)
 (old:derives G(Evidence.packet(e 5)(e 6)b n A B))(depth:le G n b)(la:le G A b)(lb:le G B b)
 (fee:le G(it 674 b)z)(vr:le G z(e 5)):derives G(Evidence.packet(e 5)(e 6)z n B A).
Proof.
 eapply(Evidence.read _ _ _ _ _ _ _ _ old). intros J f m x y ep row;rewrite Evidence.moved.
 pose(w:=Fold.move _ _ _ _ m world). pose proof(m _ fee)as pay.
 cbn [rename_formula]in pay;rewrite ArithmeticTermTowerBounds.iterate_rename in pay.
 exact(write J _ _ _ _ _ _ _ _ _ _ _ _ (Fold.receiver _ _ w)(Fold.six _ _ w)row(m _ depth)(m _ la)(m _ lb)pay(m _ vr)).
Qed.
Lemma at_child (write:reverse_rows) G e c p d C s r X (world:Fold.world G e)(strict:le G(Succ p)c)
 (tree:derives G(tr e p(ej d C s r X)))(ih:derives G(Query.task e p(ej d C s r X))):
 derives G(Query.task e c(ej d C r s X)).
Proof.
 apply Query.put;intros J f m v fit req;rewrite ArithmeticTypedSourceApplicationRules.ej_rename in req.
 destruct(Select.from_query _ _ _ _ _ _ _ _ _ req)as [num cap mark rw sw L R].
 pose(w:=Fold.move _ _ _ _ m world).
 pose(nfit:=transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 num)
   (ArithmeticTermTowerBounds.increasing 674 J (t(act f e)0))).
 pose(lfit:=full _ _ _ _ _ _ L). pose(rfit:=full _ _ _ _ _ _ R).
 pose proof(Slot.tree_ren _ _ _ _ _ _ m tree)as row;rewrite ArithmeticTypedSourceApplicationRules.ej_rename in row.
 pose proof(m _ ih)as task;rewrite Slot.task_ren,ArithmeticTypedSourceApplicationRules.ej_rename in task.
 eapply(Select.child J(act f e)(rn f c)(rn f p)(rn f d)(rn f C)(rn f s)(rn f r)(rn f X)(v 5)(v 7)(v 6)
   (v 16)674 _ ltac:(vm_compute;lia)w row task(m _ strict)cap mark rw sw num R L).
 intros I g u z base room packet;unfold Query.output;rewrite Evidence.moved.
 pose proof(u _ nfit)as n0;pose proof(u _ lfit)as l0;pose proof(u _ rfit)as r0.
 cbn [rename_formula]in n0,l0,r0;rewrite ArithmeticTermTowerBounds.iterate_rename in n0,l0,r0.
 exact(reverse_packet write I(act g(act f e)) _ _ _ _ _ (Fold.move _ _ _ _ u w)packet
   (transitive _ _ _ _ n0 base)(transitive _ _ _ _ r0 base)(transitive _ _ _ _ l0 base)room(u _ sw)).
Qed.
Theorem branch (write:reverse_rows):Fold.branch RuleGraph.symmetry.
Proof.
 intros G e c a cs w past root ls guard tests.
 eapply(Slot.open_child G e c _ _ cs _ 0 _ w past root ls ltac:(change(0<1);lia)).
 intros J f m p strict row ih.
 change(derives J(tr(act f e)p(rn f(ej(a 0)(a 1)(a 4)(a 5)(a 6)))))in row.
 change(derives J(Query.task(act f e)p(rn f(ej(a 0)(a 1)(a 4)(a 5)(a 6)))))in ih.
 change(derives J(rename_formula f(Query.task e c(ej(a 0)(a 1)(a 5)(a 4)(a 6))))).
 rewrite Slot.task_ren,ArithmeticTypedSourceApplicationRules.ej_rename.
 rewrite ArithmeticTypedSourceApplicationRules.ej_rename in row,ih.
 exact(at_child write _ _ _ _ _ _ _ _ _(Fold.move _ _ _ _ m w)strict row ih).
Qed.
Definition rule9:Fold.branch RuleGraph.symmetry:=branch Logical.reverse.
Print Assumptions rule9.
