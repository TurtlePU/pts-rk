(** The economic bound refers to the same SContract key as the physical
    Context row. The three stored syntax fields remain available to callers. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticTermTowerBounds.
From ManuscriptPassOutputs Require CutBeta.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingViews TypingProgram.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptConversionBeta Require Price Fields Projection.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation sub C S k z t x:=(fact S(Succ C)Substitute[k;z;t;x]).
Local Abbreviation sc C S n t:=(fact S(Succ C)Scope[n;t]).
Local Abbreviation raw C S:=(model C S(Succ C)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation red:=SignedRows.redex.
Local Abbreviation key:=SignedRows.contraction.
Local Abbreviation Q:=Double.ceiling.
Lemma red_ren a b u f:rn f(red a b u)=red(rn f a)(rn f b)(rn f u).
Proof. unfold SignedRows.redex;rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Theorem choose G C S W R V H n k z A b u t x y d h Z
 (src:derives G(raw C S))(dst:derives G(raw W R))(joint:derives G(TypingProgram.model V R(Succ W)H))
 (cut:derives G(Le k n))(operand:derives G(sc C S n z))(original:derives G(sc C S(Succ n)(red A b u)))
 (beta:derives G(sub C S Zero u b t))(left:derives G(sub C S k z(red A b u)x))(right:derives G(sub C S k z t y))
 (rw:derives G(Le(it 153 C)W))(tv:derives G(Le(Workspace.price C)V))
 (active:derives G(Le z(Q d)))(old:derives G(Le(key A b u)(Q h)))
 (use:forall J f,moves G J f->forall ar br ur l,
  derives J(Eq(rn f x)(red ar br ur))->
  derives J(fact(rn f S)(Succ(rn f C))Shift[Zero;rn f z;l])->
  derives J(sub(rn f C)(rn f S)(rn f k)(rn f z)(rn f A)ar)->
  derives J(sub(rn f C)(rn f S)(Succ(rn f k))l(rn f b)br)->
  derives J(sub(rn f C)(rn f S)(rn f k)(rn f z)(rn f u)ur)->
  derives J(sub(rn f W)(rn f R)Zero ur br(rn f y))->
  derives J(fact(rn f H)(Succ(rn f V))Context[rn f n;key ar br ur;rn f x;rn f y])->
  derives J(Le(key ar br ur)(Q(Double.score(rn f d)(rn f h))))->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Projection.expose _ _ _ _ _ _ _ _ _ _ src left).
 intros J f m ar br ur l shape lift ann body arg.
 pose proof(m _ src)as s;pose proof(m _ dst)as r;rewrite model_rename in s,r.
 pose proof(m _ joint)as six;rewrite model_ren in six.
 pose proof(m _ operand)as z0;pose proof(m _ original)as o;pose proof(m _ beta)as beta0.
 pose proof(m _ left)as lhs;pose proof(m _ right)as rhs;rewrite fact_rename in z0,o,beta0,lhs,rhs.
 cbn [map rename_term]in o,lhs;rewrite red_ren in o,lhs.
 pose proof(m _ rw)as raw_room;pose proof(m _ tv)as six_room;cbn [rename_formula]in raw_room,six_room.
 unfold Workspace.price in six_room;rewrite ArithmeticTermTowerBounds.iterate_rename in raw_room,six_room.
 pose proof(m _ old)as price;cbn [rename_formula]in price;rewrite Price.key_ren in price.
 destruct(Fields.write J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s r six(m _ cut)z0 o beta0 lhs rhs
  raw_room six_room shape lift ann body arg(m _ active)price)as [[square row]bound].
 exact(use J f m ar br ur l shape lift ann body arg square row bound).
Qed.
Theorem root G C S W R V H n k z A b u t x y d h
 (src:derives G(raw C S))(dst:derives G(raw W R))(joint:derives G(TypingProgram.model V R(Succ W)H))
 (cut:derives G(Le k n))(operand:derives G(sc C S n z))(original:derives G(sc C S(Succ n)(red A b u)))
 (beta:derives G(sub C S Zero u b t))(left:derives G(sub C S k z(red A b u)x))(right:derives G(sub C S k z t y))
 (rw:derives G(Le(it 153 C)W))(tv:derives G(Le(Workspace.price C)V))
 (active:derives G(Le z(Q d)))(old:derives G(Le(key A b u)(Q h))):
 derives G(CutBeta.step V H(Q(Double.score d h))n x y).
Proof.
 eapply(choose G C S W R V H n k z A b u t x y d h _ src dst joint cut operand original beta left right rw tv active old).
 intros J f m ar br ur l shape lift ann body arg square row bound;rewrite CutBeta.step_ren.
 exact(CutBeta.put _ _ _ _ _ (key ar br ur)_ _ bound row).
Qed.
Print Assumptions choose.
Print Assumptions root.
