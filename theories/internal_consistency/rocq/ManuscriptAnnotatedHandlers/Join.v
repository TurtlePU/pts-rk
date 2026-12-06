(** Price both signed keys at the larger of their actual comparison digits.
    The two middle erasures need only code the same selected full term. *)
From Stdlib Require Import List.
From ManuscriptSignedLogical Require Logical.
From ManuscriptAnnotatedEquality Require Client.
From ManuscriptFinalConv Require Evidence.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticDiscreteOrder ArithmeticTermTowerBounds ArithmeticCallBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation pkt:=Evidence.packet.
Lemma rows_ren V H b n A B x y ep f:rename_formula f(Evidence.rows V H b n A B x y ep)=
 Evidence.rows(rn f V)(rn f H)(rn f b)(rn f n)(rn f A)(rn f B)(rn f x)(rn f y)(rn f ep).
Proof. unfold Evidence.rows;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma packets G W R V H n A B C z b(raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (lhs:derives G(pkt V H b n A B))(rhs:derives G(pkt V H b n B C))
 (dn:le G n b)(la:le G A b)(mb:le G B b)(rc:le G C b)(fee:le G(it 674 b)z)(vr:le G z V):
 derives G(pkt V H z n A C).
Proof.
 eapply(Evidence.read _ _ _ _ _ _ _ _ lhs);intros J f m x u p l;rewrite Evidence.moved.
 pose proof(m _ rhs)as right;rewrite Evidence.moved in right.
 eapply(Evidence.read _ _ _ _ _ _ _ _ right);intros I g move v y q r;rewrite Evidence.moved.
 pose proof(move _ l)as left;rewrite rows_ren in left.
 pose proof(move _ (m _ raw))as raw';rewrite !model_rename in raw'.
 pose proof(move _ (m _ six))as six';rewrite !TypingViews.model_ren in six'.
 pose proof(move _ (m _ fee))as cost;cbn[rename_formula]in cost;rewrite !ArithmeticTermTowerBounds.iterate_rename in cost.
 eapply Logical.join;[exact raw'|exact six'|exact left|exact r|exact(move _ (m _ dn))|
  exact(move _ (m _ la))|exact(move _ (m _ mb))|exact(move _ (m _ rc))|exact cost|exact(move _ (m _ vr))].
Qed.
Theorem digits G W R V H n A B C z u v(raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (lhs:derives G(pkt V H u n A B))(rhs:derives G(pkt V H v n B C))
 (dn:le G n u)(la:le G A u)(mb:le G B u)(rc:le G C u)(lfee:le G(it 674 u)z)(rfee:le G(it 674 v)z)(vr:le G z V):
 derives G(pkt V H z n A C).
Proof.
 eapply or_elim;[exact(ArithmeticDiscreteOrder.compare G u v)| |].
 - pose(leq:=here G(Le u v)). eapply(packets _ W R V H n A B C z v);[apply under,raw|apply under,six|
    eapply Client.widen;[apply under,lhs|exact leq]|apply under,rhs|
    exact(transitive _ _ _ _ (under _ _ _ dn)leq)|exact(transitive _ _ _ _ (under _ _ _ la)leq)|
    exact(transitive _ _ _ _ (under _ _ _ mb)leq)|exact(transitive _ _ _ _ (under _ _ _ rc)leq)|apply under,rfee|apply under,vr].
 - eapply(packets _ W R V H n A B C z u);[apply under,raw|apply under,six|apply under,lhs|
    eapply Client.widen;[apply under,rhs|apply ArithmeticCallBounds.forget_successor,here]|
    apply under,dn|apply under,la|apply under,mb|apply under,rc|apply under,lfee|apply under,vr].
Qed.
Print Assumptions digits.
