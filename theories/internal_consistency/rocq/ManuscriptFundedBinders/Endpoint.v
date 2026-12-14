(** Funded replays of the original product, abstraction and their two
    congruence clauses, on either kind of recorded source tape. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From ManuscriptFundedBinders Require Source Plan Shape Choose Guards Collect.
From ManuscriptFundedStructural Require Stage Envelope.
From ManuscriptFundedReplay Require Rules.
From ManuscriptFundedImages Require Lift Packet.
From ManuscriptFundedBeta Require Numeral.
From ManuscriptFundedBetaEndpoint Require Depths.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Section Open.
Context {G k mode e v s a ps n g tape w m Z h}(D:Stage.data G(Shape.rule k)mode e v s a ps n g tape w m)
 (pred:derives G(Eq(Succ h)s))(use:Envelope.consume G(Shape.rule k)mode e v s a ps Z).
Lemma domain dm l (paid:derives G(Le dm(e 7)))(number:derives G(fact(e 6)(Succ(e 5))Natural[dm;Succ m]))
 (price:derives G(Le l(e 7)))(raised:derives G(Lift.row mode e w l)):derives G Z.
Proof.
 assert(sc:derives G(fact(e 2)(Succ(e 1))Scope[a 2;a 4])).
 { destruct k;exact(snd(Source.guard D)4 ltac:(cbn;lia)). }
 eapply(Packet.read _ _ _ _ _ _ _ (Source.generate G mode e w tape(v 6)n g(a 2)m(a 4)
 (Stage.setup D)(Stage.geometry D)(Stage.fees D)(Stage.roots D)(Stage.history D)(Source.at_depth D)(Stage.num D)sc)).
 intros J f mv0 A cost image scope.
 eapply(Choose.run J k mode(act f e)(act f v)(rn f s)(act f a)(map(rn f)ps)(rn f n)(rn f g)(rn f tape)(act f w)(rn f m)
 (rn f dm)(rn f l)A(rn f h)_ (Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv0 D));[|exact(mv0 _ pred)|exact(Envelope.next _ _ _ _ _ _ _ _ _ _ _ mv0 use)].
 constructor.
 - exact(mv0 _ paid).
 - pose proof(mv0 _ number)as N;rewrite fact_rename in N;exact N.
 - exact(mv0 _ price).
 - rewrite <-Plan.lift_ren;exact(mv0 _ raised).
 - exact(and_intro _ _ _ cost(and_intro _ _ _ image scope)).
Qed.
End Open.
Section Numeral.
Context {G k mode e v s a ps n g tape w m Z h}(D:Stage.data G(Shape.rule k)mode e v s a ps n g tape w m)
 (pred:derives G(Eq(Succ h)s))(use:Envelope.consume G(Shape.rule k)mode e v s a ps Z).
Lemma donor dm (paid:derives G(Le dm(e 7)))(number:derives G(fact(e 6)(Succ(e 5))Natural[dm;Succ m])):derives G Z.
Proof.
 eapply(Lift.read _ _ _ _ _ (Lift.select G mode e w tape(v 6)n g(a 2)
 (Stage.setup D)(Stage.geometry D)(Stage.fees D)(Stage.roots D)(Stage.history D)(Source.at_depth D))).
 intros J f mv0 l cost raised.
 eapply(domain (Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv0 D)(mv0 _ pred)
 (Envelope.next _ _ _ _ _ _ _ _ _ _ _ mv0 use)(rn f dm)l(mv0 _ paid));[|exact cost|exact raised].
 pose proof(mv0 _ number)as N;rewrite fact_rename in N;exact N.
Qed.
End Numeral.
Theorem local k:Stage.local(Shape.rule k).
Proof.
 intros G mode e v s a ps n g tape w m Z h D pred use.
 eapply(Numeral.successor G(e 1)(e 7)(e 5)(e 6)m Z(Source.size D)
 (Depths.stage G 128 _ _ ltac:(lia)(and_left _ _ _(Stage.fees D)))
 (Depths.stage G 0 _ _ ltac:(lia)(and_left _ _ _(and_right _ _ _(Stage.fees D))))(Stage.dest D)).
 intros J f mv0 dm paid number.
 exact(donor(Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv0 D)(mv0 _ pred)
 (Envelope.next _ _ _ _ _ _ _ _ _ _ _ mv0 use)dm paid number).
Qed.
Theorem rule k:Rules.at_rule(Shape.rule k).
Proof. apply Envelope.rule,Stage.positive;[destruct k;cbn;lia|exact(local k)]. Qed.
Definition product:Rules.at_rule RuleGraph.product:=rule Shape.product.
Definition abstraction:Rules.at_rule RuleGraph.abstraction:=rule Shape.abstraction.
Definition product_equality:Rules.at_rule RuleGraph.product_eq:=rule Shape.product_eq.
Definition lambda_equality:Rules.at_rule RuleGraph.lambda_eq:=rule Shape.abstraction_eq.
Print Assumptions product.
Print Assumptions abstraction.
Print Assumptions product_equality.
Print Assumptions lambda_equality.
