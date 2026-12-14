(** Compare the principal body of the processed operator with the product
    used at the call site. Intermediate conversion types may be arbitrary. *)
From Stdlib Require Import List.
From ManuscriptConvertedOperator Require Path Spine.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptPositiveDescent Require HeadGrade.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticPass Require Workspace GradeDispatch.
From AgreementIntegration Require AgreementProductPacket AgreementProductFields AgreementProjectedRows AgreementOpeningFrame AgreementRebase.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticTreeDeductions ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation env:=(nat->term). Local Abbreviation act:=ErasureFunctionViews.acted.
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right.
Definition agreement (p q:env) n a b c d A B C D :=
 And(Eq a c)(And(Eq b d)(Or(And(Eq A C)(Eq B D))
 (AgreementProductPacket.fields(p 0)(p 1)(p 11)(p 12)(q 13)(q 14)n A B C D))).
Lemma agreement_ren p q n a b c d A B C D f:
 rename_formula f(agreement p q n a b c d A B C D)=
 agreement(act f p)(act f q)(rn f n)(rn f a)(rn f b)(rn f c)(rn f d)(rn f A)(rn f B)(rn f C)(rn f D).
Proof. unfold agreement;cbn [rename_formula];rewrite AgreementProductPacket.fields_ren;reflexivity. Qed.

Lemma literal G p q n a b c d A B C D
 (eq:derives G(Eq(prod a b A B)(prod c d C D))):
 derives G(agreement p q n a b c d A B C D).
Proof.
 pose(f:=ArithmeticBinaryConstructors.binary_first _ TPi _ _ _ _ eq).
 pose(m:=ArithmeticBinaryConstructors.binary_first _ TApp _ _ _ _ f).
 apply and_intro;[eapply ArithmeticTreeDeductions.unary_injective;exact(ArithmeticBinaryConstructors.binary_first _ TApp _ _ _ _ m)|].
 apply and_intro;[eapply ArithmeticTreeDeductions.unary_injective;exact(ArithmeticBinaryConstructors.binary_second _ TApp _ _ _ _ m)|].
 apply or_left,and_intro;[exact(ArithmeticBinaryConstructors.binary_second _ TApp _ _ _ _ f)|
 exact(ArithmeticBinaryConstructors.binary_second _ TPi _ _ _ _ eq)].
Qed.

Lemma compare G e p q key B c d C D x y t
 (M:derives G(Path.resources e))(s:AgreementProjectedRows.supply G p)(o:AgreementOpeningFrame.opening G p q)
 (wr:derives G(Le(e 2)(p 2)))(vr:derives G(Le(e 15)(p 0)))
 (ev:derives G(Path.evidence e key B(prod c d C D)x y t)):
 derives G(agreement p q(e 6)(e 12)(e 13)c d(e 10)B C D).
Proof.
 (* Projection is run in G, so its allocated-model records can be reused
    under either assumption of the object disjunction. *)
 eapply or_elim;[exact ev|apply literal,here|].
 match goal with |-derives (?F::?J) _ => pose (m:=fun A (a:derives G A)=>under _ F _ a);
   pose (branch:=here J F); pose(K:=F::J) end.
 pose(mm:=m _ M).
 assert(lifted:forall op xs,derives K (fact(e 16)(Succ(e 15))op xs)->derives K (fact(p 1)(Succ(p 0))op xs)).
 { intros op xs r;eapply AgreementRebase.store;[exact(L _ _ _(R _ _ _ mm))|exact(m _ (AgreementProjectedRows.original _ _ s))|
   exact(m _ wr)|exact(L _ _ _(R _ _ _(R _ _ _ mm)))|exact(m _ (AgreementProjectedRows.source _ _ s))|exact(m _ vr)|exact r]. }
 pose(lo:=lifted _ _ (Path.copy _ _ _ _ mm (L _ _ _(R _ _ _ branch)))).
 pose(hi:=lifted _ _ (Path.copy _ _ _ _ mm (L _ _ _(R _ _ _(R _ _ _ branch))))).
 pose(tree:=lifted _ _ (R _ _ _(R _ _ _(R _ _ _ branch)))).
 assert(s':AgreementProjectedRows.supply K p).
 { destruct s;constructor;intros;apply m;auto. }
 assert(o':AgreementOpeningFrame.opening K p q).
 { destruct o;constructor;apply m;assumption. }
 pose(parts:=AgreementProductFields.product_fields _ p q _ _ _ _ _ _ _ _ _ _ _ _ s' o' lo hi tree).
 apply and_intro;[exact(L _ _ _ parts)|apply and_intro;[exact(L _ _ _(R _ _ _ parts))|apply or_right;exact(R _ _ _(R _ _ _ parts))]].
Qed.

Theorem from_pair G e p q key c d C D Z
 (M:derives G(Path.resources e))(s:AgreementProjectedRows.supply G p)(o:AgreementOpeningFrame.opening G p q)
 (wr:derives G(Le(e 2)(p 2)))(vr:derives G(Le(e 15)(p 0)))
 (op:derives G(CertificateLabels.paired(e 4)(e 5)(e 0)(e 1)(e 6)(e 7)(e 8)key
 (HeadGrade.subject e)(HeadGrade.label e)(prod c d C D)(e 9)))
 (use:forall J f,TypingViews.moves G J f->forall B i j k,
 derives J(Body.stored(act f e)(rn f key)B i j k)->
 derives J(agreement(act f p)(act f q)(rn f(e 6))(rn f(e 12))(rn f(e 13))(rn f c)(rn f d)(rn f(e 10))B(rn f C)(rn f D))->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(whole:=Spine.from_pair G e key _ M op). eapply(Path.read _ _ _ _ _ whole).
 intros J f mv v bounds both. apply(use J f mv(v 0)(v 1)(v 2)(v 3)(L _ _ _ both)).
 pose proof(mv _ M)as mm;rewrite Path.resources_ren in mm.
 pose proof(L _ _ _(R _ _ _ both))as ev;rewrite Body.prod_ren in ev.
 exact(compare J(act f e)(act f p)(act f q)(rn f key)(v 0)_ _ _ _ _ _ _ mm
   (AgreementProjectedRows.move _ _ _ _ mv s)(AgreementOpeningFrame.move_opening _ _ _ _ _ mv o)(mv _ wr)(mv _ vr)ev).
Qed.
Print Assumptions from_pair.
