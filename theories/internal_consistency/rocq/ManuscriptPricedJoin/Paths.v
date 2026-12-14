(** Lift and compose literal bounded signed witnesses across the common
    raw table. All model changes preserve the bound on each proof key. *)
From ManuscriptPricedJoin Require Family Key Merge.
From ManuscriptPricedLift Require Endpoint Packet Profile.
From ManuscriptSourceSix Require Import ChurchCongruence.
From ManuscriptUntaggedEquality Require Sites.
From ManuscriptPassJoins Require BetaJoin.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptPassCertificateCost Require Double.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticBinaryConstructors ArithmeticDomainSyntax ArithmeticSourceStageSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation six V H W R := (TypingProgram.model V R(Succ W)H).
Local Abbreviation le G x y := (derives G(Le x y)).
Local Abbreviation Q := Double.ceiling.
Local Abbreviation inside := Endpoint.inside.
Local Abbreviation red := (SignedRows.redex TypingProgram.dummy).
Local Abbreviation sc W R n a := (fact R(Succ W)Scope[n;a]).
Local Abbreviation sub W R u b x := (fact R(Succ W)Substitute[Zero;u;b;x]).

Lemma lift G k S H R W V K side n x y d h
 (old:derives G(six S H W R))(new:derives G(six V K W R))(raw:derives G(model W R(Succ W)))
 (grow:le G S V)(base:le G(SignedApplication.base S side)W)(room:le G(ChurchCongruence.shell S side)V)
 (scope:derives G(sc W R n side))(price:le G side(Q d))
 (path:derives G(Sites.answer S H(Q h)(inside k n)x y)):
 derives G(Sites.answer V K(Profile.limit d h)n(Packet.plug k side x)(Packet.plug k side y)).
Proof.
 eapply Sites.take;[exact path|];intros J f p m bp eqn.
 rewrite Sites.answer_ren,Profile.limit_ren,!Packet.plug_ren.
 pose proof(m _ old)as O;pose proof(m _ new)as N;rewrite TypingViews.model_ren in O,N.
 pose proof(m _ raw)as A;rewrite model_rename in A.
 pose proof(m _ scope)as C;rewrite fact_rename in C.
 pose proof(m _ base)as B;pose proof(m _ room)as T;cbn [rename_formula] in B,T;
 rewrite ChurchCongruence.base_ren in B;rewrite ChurchCongruence.shell_ren in T.
 apply(Endpoint.lift J k (rn f S)(rn f H)(rn f R)(rn f W)(rn f V)(rn f K)
  (rn f side)(rn f n)p(rn f x)(rn f y)(rn f d)(rn f h) O N A(m _ grow) B T C);
  [destruct k;exact eqn|exact(m _ price)|exact bp].
Qed.

Lemma two G V K n bound x y z Z
 (left:derives G(Sites.answer V K bound n x y))(right:derives G(Sites.answer V K bound n y z))
 (use:forall J f (m:TypingViews.moves G J f) p q,
 le J p(rn f bound)->le J q(rn f bound)->
 derives J(SignedRows.row(rn f V)(rn f K)(rn f n)p(rn f x)(rn f y))->
 derives J(SignedRows.row(rn f V)(rn f K)(rn f n)q(rn f y)(rn f z))->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply Sites.take;[exact left|];intros J f p m bp l.
 pose proof(m _ right)as other;rewrite Sites.answer_ren in other.
 eapply Sites.take;[exact other|];intros I g q v bq r.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(v _ bp)as bp';cbn [rename_formula] in bp'.
 pose proof(v _ l)as l';unfold Sites.signed in l';rewrite fact_rename in l';cbn [map rename_term] in l'.
 unfold Sites.signed in r;repeat rewrite ArithmeticEquality.rename_term_comp in bp',bq,l',r.
 repeat rewrite ArithmeticEquality.rename_term_comp in l'. repeat rewrite ArithmeticEquality.rename_term_comp in r.
 exact(use I _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m v)(rn g p)q bp' bq l' r).
Qed.

Lemma red_ren b u f : rn f (red b u)=red(rn f b)(rn f u).
Proof. unfold SignedRows.redex;rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.

Theorem finish G V H W R n s u x t v y B h
 (six:derives G(six V H W R))(space:le G(BetaJoin.limit B)V)(w:le G W B)(ticket:le G(Key.cap 21 h)B)
 (ann:derives G(sc W R n TypingProgram.dummy))(ls:derives G(sc W R(Succ n)s))(lu:derives G(sc W R n u))
 (rs:derives G(sc W R(Succ n)t))(rv:derives G(sc W R n v))
 (lc:derives G(sub W R u s x))(rc:derives G(sub W R v t y))
 (bs:le G s(Q h))(bu:le G u(Q h))(bt:le G t(Q h))(bv:le G v(Q h))
 (left:derives G(Sites.answer V H(Q h)n(red s u)(red t u)))
 (right:derives G(Sites.answer V H(Q h)n(red t u)(red t v))):
 derives G(Sites.answer V H(Key.cap 21 h)n x y).
Proof.
 eapply two;[exact left|exact right|];intros J f m p q bp bq l r.
 rewrite Sites.answer_ren. rewrite !red_ren in l,r.
 pose proof(m _ six)as M;rewrite TypingViews.model_ren in M.
 pose proof(m _ space)as bill;cbn [rename_formula] in bill;unfold BetaJoin.limit in bill;
 rewrite ArithmeticTermTowerBounds.iterate_rename in bill.
 pose proof(m _ ann)as a;pose proof(m _ ls)as b;pose proof(m _ lu)as u'.
 pose proof(m _ rs)as t';pose proof(m _ rv)as v';pose proof(m _ lc)as lc';pose proof(m _ rc)as rc'.
 rewrite fact_rename in a,b,u',t',v',lc',rc'.
 exact(Merge.rows J (rn f V)(rn f H)(rn f W)(rn f R)(rn f n)(rn f s)(rn f u)(rn f x)
  (rn f t)(rn f v)(rn f y)p q(rn f B)(rn f h) M bill(m _ w)(m _ ticket) a b u' t' v' lc' rc'
  l r (m _ bs)(m _ bu)(m _ bt)(m _ bv)bp bq).
Qed.
Print Assumptions lift.
Print Assumptions finish.
