(** For a common family only the operand needs contextual lifting. The
    two beta keys already fit the returned lift allowance. Two ETrans
    constructors cost four height increments each. *)
From ManuscriptPricedJoin Require Family Key Pair Paths Join.
From ManuscriptPricedLift Require Profile Packet.
From ManuscriptPassJoins Require BetaJoin.
From ManuscriptSourceSix Require Import ChurchCongruence.
From ManuscriptUntaggedEquality Require Sites.
From ManuscriptPassCertificateCost Require Double Physical.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptArithmeticTyping Require TypingViews.
From PTSrk.SelfConsistency Require Import ArithmeticScopeViews ArithmeticBinaryConstructors
 ArithmeticNumeralDeductions ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation Q := Double.ceiling.
Local Abbreviation steps := Storage.steps.
Local Abbreviation fee := Family.first.
Local Abbreviation le G a b := (derives G(Le a b)).
Local Abbreviation six V H W R := (TypingProgram.model V R(Succ W)H).
Local Abbreviation sc W R n a := (fact R(Succ W)Scope[n;a]).
Local Abbreviation sub W R u b x := (fact R(Succ W)Substitute[Zero;u;b;x]).
Local Abbreviation lam b := (TypingProgram.lam TypingProgram.dummy b).
Local Abbreviation beta b u := (unary EReduce (SignedRows.contraction TypingProgram.dummy b u)).
Definition price h := Key.cap 8 (fee h).

Lemma join_four G j x y (left:le G x(Q(steps 3 j)))(right:le G y(Q(steps 3 j))):
 le G(binary ETrans x y)(Q(steps 7 j)).
Proof.
 apply(Pair.cell G (steps 4 j)).
 - eapply transitive;[|exact(Double.tiny G(steps 2 j))].
   apply ArithmeticNumeralDeductions.order;vm_compute;lia.
 - apply(Pair.cell G (steps 2 j));assumption.
Qed.

Lemma beta_room G h k a (small:k<=24)(paid:le G a(Key.cap k h)) : le G a(Q(fee h)).
Proof.
 eapply transitive;[exact paid|]. eapply transitive;[|apply(Pair.grow k 24);exact small].
 apply Double.mono,Physical.steps_mono,Profile.raw.
Qed.

Lemma key G h b u v p (bb:le G b(Q h))(bu:le G u(Q h))(bv:le G v(Q h))(bp:le G p(Q(fee h))):
 le G(BetaJoin.both_code b u b v p)(price h).
Proof.
 pose(a:=fun o=>SignedRows.regs[b;o]).
 assert(inputs:forall o,le G o(Q h)->forall i,le G(a o i)(Q h)).
 { intros o s [|[|i]];cbn [a SignedRows.regs nth];try assumption;destruct i;apply zero. }
 pose(z:=Profile.base(Family.side h)h).
 pose(back:=Key.paid (Key.unary_key ESym (Key.beta(Key.field 0)(Key.field 1))) G (a u) h (inputs _ bu)).
 pose(last:=Key.paid (Key.beta(Key.field 0)(Key.field 1)) G (a v) h (inputs _ bv)).
 pose(prefix:=join_four G(steps 21 z) _ _ (beta_room G h 13 _ ltac:(lia) back)bp).
 apply(join_four G(steps 25 z));[exact prefix|].
 exact(transitive _ _ _ _ (beta_room G h 11 _ ltac:(lia) last)(Double.bump 4 G(fee h))).
Qed.

Theorem erased G S H W R V K n b u v x y e h B
 (old:derives G(six S H W R))(dst:derives G(six V K W R))(raw:derives G(model W R(Succ W)))
 (grow:le G S V)(base:le G(SignedApplication.base S(lam b))W)(lift_room:le G(ChurchCongruence.shell S(lam b))V)
 (space:le G(BetaJoin.limit B)V)(wb:le G W B)(lift_slot:le G(Q(fee h))B)
 (fn:derives G(sc W R n(lam b)))(lu:derives G(sc W R n u))(rv:derives G(sc W R n v))
 (lc:derives G(sub W R u b x))(rc:derives G(sub W R v b y))(edge:derives G(SignedRows.row S H n e u v))
 (bb:le G b(Q h))(bu:le G u(Q h))(bv:le G v(Q h))(be:le G e(Q h)):
 derives G(Sites.answer V K(price h)n x y).
Proof.
 pose(parts:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode W R n TypingProgram.dummy b raw fn).
 pose(lifted:=Paths.lift G Packet.right S H R W V K(lam b)n u v(Family.side h)h
  old dst raw grow base lift_room fn (Family.abstraction G h b bb)(Sites.put _ _ _ _ _ _ _ _ be edge)).
 eapply(Sites.take G V K (Q(fee h))n(SignedRows.redex TypingProgram.dummy b u)
  (SignedRows.redex TypingProgram.dummy b v) _ lifted).
 intros J f p m bp eqn;rewrite Sites.answer_ren;rewrite !Paths.red_ren in eqn.
 pose proof(m _ dst)as D;rewrite TypingViews.model_ren in D.
 pose proof(m _ space)as bill;cbn [rename_formula] in bill;unfold BetaJoin.limit in bill;rewrite ArithmeticTermTowerBounds.iterate_rename in bill.
 pose proof(m _ (and_left _ _ _ parts))as ann;pose proof(m _ (and_right _ _ _ parts))as body.
 pose proof(m _ lu)as L;pose proof(m _ rv)as R';pose proof(m _ lc)as lc';pose proof(m _ rc)as rc'.
 rewrite fact_rename in ann,body,L,R',lc',rc'.
 apply(Sites.put _ _ _ _ _ _ _ _ (key J(rn f h)(rn f b)(rn f u)(rn f v)p(m _ bb)(m _ bu)(m _ bv)bp)).
 exact(Join.install J _ _ _ _ _ _ _ _ _ _ _ p (rn f B) D bill(m _ wb)
  (transitive _ _ _ _ bp(m _ lift_slot)) ann body L body R' lc' rc' eqn).
Qed.
Print Assumptions erased.
