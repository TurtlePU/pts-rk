(** Price both projected field equalities from the processed operator proof
    and the caller's product, including conversions through other shapes. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From ManuscriptConvertedOperator Require Path Spine.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptPositiveDescent Require HeadGrade.
From ManuscriptDegreeDescent Require Import StayedLambda.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticPass Require GradeDispatch.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptProjectionCost Require Accepted Packet Receiver.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ErasureFunctionViews.acted.
Local Abbreviation L:=and_left.
Local Abbreviation R:=and_right.

Lemma compare G e key B a b C D x y t z T P V H
 (M:derives G(Path.resources e)) (raw:derives G(model T P(Succ T)))
 (six:derives G(TypingProgram.model V P(Succ T)H))
 (depth:derives G(Le(e 6)z))(proof_size:derives G(Le key z))
 (left:derives G(Le(Path.principal e B)z))(right:derives G(Le(prod a b C D)z))
 (room:derives G(Le(it 374 z)T))(fund:derives G(Le(it 36 T)V))
 (ev:derives G(Path.evidence e key B(prod a b C D)x y t)):
 derives G(Or(Eq(Path.principal e B)(prod a b C D))
             (Packet.fields V H V H(it 219 z)(e 6)(e 10)B C D)).
Proof.
 eapply(GradeDispatch.either _ _ _ _ ev);intros J move row.
 - exact(or_left _ _ _ row).
 - apply or_right.
   pose(mm:=move _ M).
   eapply(Accepted.fields J (e 15)(e 16)(e 2)(e 3)(e 6)(e 12)(e 13)a b(e 10)B C D x y t z).
   + exact(L _ _ _(R _ _ _ mm)).
   + exact(L _ _ _(R _ _ _(R _ _ _ mm))).
   + exact(move _ depth).
   + exact(transitive _ _ _ _ (L _ _ _ row)(move _ proof_size)).
   + exact(move _ left).
   + exact(move _ right).
   + exact(Path.copy _ _ _ _ mm (L _ _ _(R _ _ _ row))).
   + exact(Path.copy _ _ _ _ mm (L _ _ _(R _ _ _(R _ _ _ row)))).
   + exact(R _ _ _(R _ _ _(R _ _ _ row))).
   + exact(move _ raw).
   + exact(move _ six).
   + exact(move _ room).
   + exact(move _ fund).
Qed.

Theorem from_pair G e key a b C D z T P V H Z
 (M:derives G(Path.resources e)) (raw:derives G(model T P(Succ T)))
 (six:derives G(TypingProgram.model V P(Succ T)H))
 (op:derives G(CertificateLabels.paired(e 4)(e 5)(e 0)(e 1)(e 6)(e 7)(e 8)key
     (HeadGrade.subject e)(HeadGrade.label e)(prod a b C D)(e 9)))
 (depth:derives G(Le(e 6)z))(proof_size:derives G(Le key z))(caller:derives G(Le(prod a b C D)z))
 (room:derives G(Le(it 374 z)T))(fund:derives G(Le(it 36 T)V))
 (use:forall J f,TypingViews.moves G J f->forall B i j k,
   derives J(Body.stored(act f e)(rn f key)B i j k)->
   derives J(Or(Eq(Path.principal(act f e)B)(rn f(prod a b C D)))
     (Packet.fields(rn f V)(rn f H)(rn f V)(rn f H)(it 219(rn f z))(rn f(e 6))(rn f(e 10))B(rn f C)(rn f D)))->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Spine.at_bound _ _ _ _ _ _ M op proof_size caller).
 intros J f mv B i j k x y t body left ev.
 apply(use J f mv B i j k body).
 rewrite Body.prod_ren in ev |- *.
 pose proof(mv _ M)as mm;rewrite Path.resources_ren in mm.
 pose proof(mv _ raw)as rr;rewrite model_rename in rr.
 pose proof(mv _ six)as ss;rewrite model_ren in ss.
 pose proof(mv _ caller)as other;cbn [rename_formula]in other;rewrite Body.prod_ren in other.
 pose proof(mv _ room)as cap;pose proof(mv _ fund)as grow;
 cbn [rename_formula]in cap,grow;rewrite ArithmeticTermTowerBounds.iterate_rename in cap,grow.
 exact(compare J(act f e)(rn f key)B(rn f a)(rn f b)(rn f C)(rn f D)x y t(rn f z)(rn f T)(rn f P)(rn f V)(rn f H)
 mm rr ss(mv _ depth)(mv _ proof_size)left other cap grow ev).
Qed.
Print Assumptions from_pair.
