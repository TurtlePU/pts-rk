(** A paid child at the shortened, extended telescope suffices for the
    physical lambda root.  Component bounds come from the output syntax
    even when the substitution evidence lives in a larger raw model. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticFactTransport ArithmeticCallBounds
 ArithmeticEquality ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticSourceModelWitnesses.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptPassCertificateCost Require Pricing Growth.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptPassSignedWalk Require Install.
From ManuscriptPassDeletedRules Require LambdaTyping LambdaWires.
From ManuscriptErasureSubstitute Require ProductPayload.
From ManuscriptPassRounds Require RoundLogic.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation env:=RoundLogic.env. Local Abbreviation rn:=rename_term. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation act f e:=(RoundLogic.mapped (rn f) e).
Local Abbreviation pair:=CertificateLabels.paired.
(** W,R,TV,TH,LV,LH,credit,n,D,E,a,b,A,s,B,p,i,j,g,x,y,T.
    Additional caller registers are carried through all binders. *)
Definition old (e:env):=LambdaTyping.cert (e 10)(e 11)(e 12)(e 13)(e 14)(e 15).
Definition bill (e:env):=Add(e 6)(old e).
Definition result (e:env):=Install.result (e 4)(e 5)(e 2)(e 3)(e 7)(e 8)(e 9)(e 19)(e 20)(e 21)(e 18)(bill e).
Definition datum (e:env) i:=nth i [e 7;e 8;e 9;e 10;e 11;e 19;e 20;e 21;e 16;e 17;e 18] Zero.
Record resources G (e:env) : Type := Resources {
 six:derives G(TypingProgram.model(e 2)(e 1)(Succ(e 0))(e 3)); marks:derives G(CertificateLabels.model(e 4)(e 5));
 type_room:derives G(Le(it 256(e 0))(e 2)); label_room:derives G(Le(it 256(e 0))(e 4));
 allowance:derives G(Le(e 6)(e 0)); previous:derives G(Le(old e)(e 0));
 written:forall i,derives G(Le(datum e i)(e 6)); domain:derives G(fact(e 1)(Succ(e 0))Natural[e 10;e 16]);
 codomain:derives G(fact(e 1)(Succ(e 0))Natural[e 11;e 17]); rank:derives G(fact(e 1)(Succ(e 0))Maximum[Succ(e 16);e 17;e 18])
}.
Lemma old_ren e f:rn f(old e)=old(act f e).
Proof. unfold old,LambdaTyping.cert;rewrite LabelViews.code_ren;reflexivity. Qed.
Lemma result_ren e f:rename_formula f(result e)=result(act f e).
Proof. unfold result,bill;rewrite Install.result_ren;cbn[rename_term];rewrite old_ren;reflexivity. Qed.
Lemma datum_ren e i f:rn f(datum e i)=datum(act f e)i.
Proof. destruct i as [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]];first[reflexivity|destruct i;reflexivity]. Qed.
Definition move G J f e (mv:moves G J f) (h:resources G e):resources J (act f e).
Proof.
 destruct h as [t l tr lr b o ws a c g];constructor.
 - pose proof(mv _ t)as v;rewrite model_ren in v;exact v.
 - pose proof(mv _ l)as v;unfold CertificateLabels.model in v;rewrite ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.ArithmeticRelativeHornActions.operator_rename in v;exact v.
 - pose proof(mv _ tr)as v;cbn[rename_formula]in v;rewrite ArithmeticTermTowerBounds.iterate_rename in v;exact v.
 - pose proof(mv _ lr)as v;cbn[rename_formula]in v;rewrite ArithmeticTermTowerBounds.iterate_rename in v;exact v.
 - exact(mv _ b).
 - pose proof(mv _ o)as v;cbn[rename_formula]in v;rewrite old_ren in v;exact v.
 - intro i;pose proof(mv _ (ws i))as v;cbn[rename_formula]in v;rewrite datum_ren in v;exact v.
 - pose proof(mv _ a)as v;rewrite fact_rename in v;exact v.
 - pose proof(mv _ c)as v;rewrite fact_rename in v;exact v.
 - pose proof(mv _ g)as v;rewrite fact_rename in v;exact v.
Qed.
Definition packet (e:env) X t Y h:=Install.result(e 4)(e 5)(e 2)(e 3)(Succ(e 7))(TypingProgram.extend(e 8)X)
 (TypingProgram.extend(e 9)(e 16)) t h Y (e 17)(Add(e 6)(e 15)).
Lemma change_wires G LV LH V H n D E q s h T g x y U (sx:derives G(Eq x s))(hy:derives G(Eq y h))(tu:derives G(Eq U T))
 (p:derives G(pair LV LH V H n D E q s h T g)):derives G(pair LV LH V H n D E q x y U g).
Proof. apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ p)].
   exact(eq_reflexivity _ _,(eq_reflexivity _ _,(eq_reflexivity _ _,(eq_reflexivity _ _,(symmetry _ _ _ sx,(symmetry _ _ _ tu,(eq_reflexivity _ _,tt))))))).
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ p)];exact(eq_reflexivity _ _,(symmetry _ _ _ hy,tt)).
Qed.
Theorem resident G e X t Y h q (r:resources G e) (sx:derives G(Eq(e 19)(lam X t)))
 (sy:derives G(Eq(e 20)(lam(SubjectTags.grades(e 10)(e 11))h)))(su:derives G(Eq(e 21)(prod(e 10)(e 11)X Y)))
 (fee:derives G(Storage.paid(Add(e 6)(e 15))q))
 (child:derives G(pair(e 4)(e 5)(e 2)(e 3)(Succ(e 7))(TypingProgram.extend(e 8)X)(TypingProgram.extend(e 9)(e 16))q t h Y(e 17))):
 derives G(result e).
Proof.
 pose (w:=written G e r).
 pose (upper:=fun i z v (eq:derives G(Eq (datum e i) z)) (bound:derives G(Le(Succ v)z)) =>
   transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ bound) (left_equality _ _ _ _ eq (w i))).
 pose (xb:=upper 5 _ X sx (ArithmeticBinaryConstructors.first_bound _ _ _ _)).
 pose (tb:=upper 5 _ t sx (ArithmeticBinaryConstructors.second_bound _ _ _ _)).
 pose (yb:=upper 7 _ Y su (ArithmeticBinaryConstructors.second_bound _ _ _ _)).
 pose (hb:=upper 6 _ h sy (ArithmeticBinaryConstructors.second_bound _ _ _ _)).
 assert (fields:forall i,derives G(Le(nth i[e 10;e 11;X;t;Y]Zero)(e 6))).
 { intros [|[|[|[|[|i]]]]];first[exact(w 3)|exact(w 4)|exact xb|exact tb|exact yb|destruct i;apply zero]. }
 set (a:=LambdaTyping.registers(e 7)(e 8)(e 9)(e 10)(e 11)X t Y q(e 16)(e 17)(e 18)).
 assert (data:Pricing.raw_room G(e 0)SubjectTags.lambda_case a).
 { intros [|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]] ar other;cbn[Pricing.rule TypingRows.arity]in ar;try lia;
   try solve[exfalso;apply other;cbn[Pricing.proof_slots In];tauto].
   all:eapply transitive;[|exact(allowance _ _ r)].
   all:first [exact(w 0)|exact(w 1)|exact(w 2)|exact(w 3)|exact(w 4)|exact xb|exact tb|exact yb|
      exact(w 8)|exact(w 9)|exact(w 10)]. }
 pose (out:=LambdaTyping.write G (e 0)(e 1)(e 2)(e 3)(e 4)(e 5)(e 6)(e 7)(e 8)(e 9)(e 10)(e 11)
   (e 12)(e 13)(e 14)(e 15)X t Y q h(e 16)(e 17)(e 18)(six _ _ r)(marks _ _ r)(type_room _ _ r)(label_room _ _ r)
   (allowance _ _ r)(previous _ _ r)data fields (transitive _ _ _ _ hb (allowance _ _ r)) fee child
   (domain _ _ r)(codomain _ _ r)(rank _ _ r)).
 eapply Install.put;apply and_intro;[exact(and_left _ _ _ out)|eapply change_wires;[exact sx|exact sy|exact su|exact(and_right _ _ _ out)]].
Qed.
Theorem write G e X t Y h (r:resources G e) (sx:derives G(Eq(e 19)(lam X t)))
 (sy:derives G(Eq(e 20)(lam(SubjectTags.grades(e 10)(e 11))h)))(su:derives G(Eq(e 21)(prod(e 10)(e 11)X Y)))
 (child:derives G(packet e X t Y h)):derives G(result e).
Proof.
 eapply ex_elim;[exact child|].
 match goal with |-derives (?F::?I) _=>pose(mv:=ArithmeticSourceModelWitnesses.under_binder G F);
   pose (pairing:=and_right _ _ _ (and_right _ _ _ (here I F)));
   pose (fee:=and_left _ _ _ (and_right _ _ _ (here I F))) end.
 pose proof (mv _ sx)as x;pose proof (mv _ sy)as y;pose proof (mv _ su)as u;
 cbn[rename_formula]in x,y,u;rewrite LambdaWires.lam_ren in x,y;rewrite LambdaWires.grades_ren in y;rewrite ProductPayload.prod_ren in u.
 unfold shift_formula;rewrite result_ren.
 eapply resident;[exact(move _ _ _ _ mv r)|exact x|exact y|exact u|exact fee|exact pairing].
Qed.
Print Assumptions write.
