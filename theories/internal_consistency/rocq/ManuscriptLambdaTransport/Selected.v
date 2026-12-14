(** Compare the chosen parent wires using the physical body child. Only the
    right body crosses declarations, through the common transport service. *)
From Stdlib Require Import List Lia.
From ManuscriptLambdaTransport Require Open Frame Seal.
From ManuscriptSignedBinders Require Transport AtBody.
From ManuscriptAnnotatedEquality Require Fold Clock Query.
From ManuscriptAnnotatedRefl Require Endpoint.
From ManuscriptFinalConv Require Evidence.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFullCutApplication Require Choices.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation t:=Query.trace.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation occ G e d C s x:=(Agreement.occurrence G(t e)(e 2)d C s x).
Local Abbreviation output e z n X Y:=(Evidence.packet(e 5)(e 6)z n X Y).
Local Abbreviation code e n X x:=(fact(e 6)(Succ(e 5))Code[n;X;x]).
Local Arguments Frame.physical {G e a p q u n z}.
Local Arguments Frame.decoded {G e a p q u n z}.
Local Arguments Frame.extended {G e a p q u n z}.
Definition world G e a p q u n z (F:Frame.data G e a p q u n z):Fold.world G e.
Proof. destruct(Frame.physical F)as [[[[w _]_ ]_]_];exact w. Defined.
Local Arguments world {G e a p q u n z}.
Local Ltac moved_occ m o:=let h:=fresh in pose proof(Choices.occurrence_move _ _ _ _ _ _ _ _ _ m o)as h;
 rewrite ?ArithmeticBinaryConstructors.binary_rename in h;exact h.
Local Ltac moved_code m x:=let h:=fresh in pose proof(m _ x)as h;rewrite fact_rename in h;exact h.
Local Ltac moved_shape m x:=let h:=fresh in pose proof(m _ x)as h;cbn [rename_formula]in h;rewrite ArithmeticBinaryConstructors.binary_rename in h;exact h.
Theorem at_bodies (sync:Transport.service) G e a p q u n z A B l r X Y x y (F:Frame.data G e a p q u n z)
 (L:occ G e(a 3)(ext(a 1)(a 4))(a 7)l)(R:occ G e(a 3)(ext(a 1)(a 5))(a 8)r)
 (P:Seal.endpoints G e n X Y A B l r x y):derives G(output e z n X Y).
Proof.
 eapply(AtBody.from_slot sync G false e a p q u r _ (Frame.physical F)R).
 intros J f m right;rewrite Evidence.moved. destruct(Frame.move _ _ _ _ _ _ _ _ _ _ m F)as [s leg num ds mark rw sw].
 destruct s as [[[[w guard] cap]pos]rows].
 eapply(Seal.from_child J(act f e));[exact w|exact leg|exact ds|exact cap|exact mark|exact rw|exact sw|moved_occ m L|exact right|
 exact(Seal.move _ _ _ _ _ _ _ _ _ _ _ _ _ m P)].
Qed.
Lemma at_left (sync:Transport.service) G e a p q u n z A l X Y x y (F:Frame.data G e a p q u n z)
 (L:occ G e(a 3)(ext(a 1)(a 4))(a 7)l)(R:occ G e(a 0)(a 1)(lam(a 5)(a 8))Y)
 (lhs:derives G(code e n X x))(rhs:derives G(code e n Y y))(shape:derives G(Eq(lam A l)X)):
 derives G(output e z n X Y).
Proof.
 eapply(Open.body G e _ _ _ _ _ _ Y _ (world F)(Frame.decoded F)(Frame.extended F)R).
 intros J f m B r right sy;rewrite Evidence.moved.
 eapply(at_bodies sync J(act f e)(act f a)(rn f p)(rn f q)(rn f u)(rn f n)(rn f z)(rn f A)B(rn f l)r _ _ (rn f x)(rn f y));
 [exact(Frame.move _ _ _ _ _ _ _ _ _ _ m F)|moved_occ m L|exact right|].
 constructor;[moved_code m lhs|moved_code m rhs|moved_shape m shape|exact sy].
Qed.
Theorem at_codes (sync:Transport.service) G e a p q u n z X Y x y (F:Frame.data G e a p q u n z)
 (L:occ G e(a 0)(a 1)(lam(a 4)(a 7))X)(R:occ G e(a 0)(a 1)(lam(a 5)(a 8))Y)
 (lhs:derives G(code e n X x))(rhs:derives G(code e n Y y)):derives G(output e z n X Y).
Proof.
 eapply(Open.body G e _ _ _ _ _ _ X _ (world F)(Frame.decoded F)(Frame.extended F)L).
 intros J f m A l left sx;rewrite Evidence.moved.
 eapply(at_left sync J(act f e)(act f a)(rn f p)(rn f q)(rn f u)(rn f n)(rn f z)A l _ _ (rn f x)(rn f y));
 [exact(Frame.move _ _ _ _ _ _ _ _ _ _ m F)|exact left|moved_occ m R|moved_code m lhs|moved_code m rhs|exact sx].
Qed.
Lemma encode G e a p q u n z s X Z(F:Frame.data G e a p q u n z)(o:occ G e(a 0)(a 1)s X)
 (use:forall J f,mv G J f->forall x,derives J(code(act f e)(rn f n)(rn f X)x)->derives J(rename_formula f Z)):derives G Z.
Proof.
 destruct F as [inp _ dn _ mark rw sw]. destruct inp as [[[[w _]cap]_]_].
 pose(trace:=Fold.trace _ _ w).
 pose(ref:=ManuscriptAnnotatedRefl.Endpoint.at_receiver _ _ _ _ _ _ _ _ _ _ _ _ _ _ trace dn o o
   (Fold.receiver _ _ w)(Fold.six _ _ w)(Clock.positive _ _ _ 1280 _ ltac:(vm_compute;lia)(Agreement.entry _ _ _ trace)cap mark)rw sw).
 eapply(Evidence.read _ _ _ _ _ _ _ _ ref);intros J f m x y ep rows;exact(use _ _ m x(and_left _ _ _ rows)).
Qed.
Theorem run (sync:Transport.service) G e a p q u n z X Y (F:Frame.data G e a p q u n z)
 (L:occ G e(a 0)(a 1)(lam(a 4)(a 7))X)(R:occ G e(a 0)(a 1)(lam(a 5)(a 8))Y):derives G(output e z n X Y).
Proof.
 eapply(encode _ _ _ _ _ _ _ _ _ _ _ F L);intros J f m x lhs;rewrite Evidence.moved.
 pose(F0:=Frame.move _ _ _ _ _ _ _ _ _ _ m F).
 assert(R0:occ J(act f e)((act f a)0)((act f a)1)(lam((act f a)5)((act f a)8))(rn f Y))by(moved_occ m R).
 assert(L0:occ J(act f e)((act f a)0)((act f a)1)(lam((act f a)4)((act f a)7))(rn f X))by(moved_occ m L).
 eapply(encode _ _ _ _ _ _ _ _ _ _ _ F0 R0);intros I g u0 y rhs;rewrite Evidence.moved.
 eapply(at_codes sync I(act g(act f e))(act g(act f a))_ _ _ _ _ _ _ (rn g x)y (Frame.move _ _ _ _ _ _ _ _ _ _ u0 F0));
 [moved_occ u0 L0|moved_occ u0 R0|moved_code u0 lhs|exact rhs].
Qed.
Print Assumptions run.
